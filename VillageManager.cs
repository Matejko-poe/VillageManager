using System;
using System.Collections.Generic;
using System.Linq;
using System.Text.RegularExpressions;
using System.Threading;
using System.Threading.Tasks;
using System.Windows.Forms;
using ExileCore;
using ExileCore.PoEMemory;
using ExileCore.PoEMemory.Components;
using ExileCore.PoEMemory.Elements.Village;
using ExileCore.PoEMemory.FilesInMemory.Village;
using ExileCore.Shared.Cache;
using ExileCore.Shared.Enums;
using ExileCore.Shared.Helpers;
using ImGuiNET;
using SharpDX;
using Vector2 = System.Numerics.Vector2;
using Vector4 = System.Numerics.Vector4;

namespace VillageManager;

public class VillageManager : BaseSettingsPlugin<VillageManagerSettings>
{
    // Gold-per-hour per speed unit baselines (market average).
    // Efficiency = speed / wagePerHour ; higher => cheaper per work unit.
    private static readonly Dictionary<string, float> AvgGphPerSpeedUnit = new()
    {
        ["Mining"]        = 5.5f,
        ["Smelting"]      = 6.5f,
        ["Farming"]       = 13.08f,
        ["Disenchanting"] = 20.66f,
        ["Shipping"]      = 7.64f,
        ["Mapping"]       = 35.7f,
    };

    private static readonly string[] BarKeywords  = ["Bar", "bar", "Bars", "bars"];
    private static readonly string[] DustKeywords = ["Dust", "dust", "Thaumaturgic"];

    private static readonly string[] ShippingStrategyNames =
    [
        "Favoured quotas",
        "Compare all 4M + 4M routes",
        "DEX Runegrafts - Riben Fell",
        "INT Runegrafts - Pondium",
        "STR Runegrafts - Kalguur",
        "STR Tattoos - Ngakanu",
        "DEX Tattoos - Te Onui",
        "INT Tattoos - Moti Aro",
        "Divines - bulk bars to Kalguur",
    ];

    private sealed record BarSpec(string Name, string ResourceId, int Value);
    private sealed record CargoLine(string Port, string Cargo, int Have, int Add, int Missing, long Value);
    private sealed record QuotaLine(string ResourceId, string Name, int Delivered, int Requested, int BonusPercent);

    // Patch 3.29 shipment values from the current cheat sheet (ore / bar).
    private static readonly BarSpec[] BarSpecs =
    [
        new("Crimson Iron Bars", "RefinedIron", 16),
        new("Orichalcum Bars", "RefinedCopper", 22),
        new("Petrified Amber Bars", "RefinedAmber", 30),
        new("Bismuth Bars", "RefinedBismuth", 50),
        new("Verisium Bars", "RefinedVerisium", 90),
    ];

    private static readonly string[] PortDisplayNames =
        ["Kingsmarch", "Riben Fell", "Ngakanu", "Pondium", "Te Onui", "Kalguur", "Moti Aro"];

    private static readonly Dictionary<string, string> RefinedResourceIds = new()
    {
        ["IronOre"] = "RefinedIron",
        ["CopperOre"] = "RefinedCopper",
        ["Amber"] = "RefinedAmber",
        ["BismuthOre"] = "RefinedBismuth",
        ["VerisiumOre"] = "RefinedVerisium",
    };

    private static readonly Dictionary<string, int> ShipmentValueByResourceId = new()
    {
        ["IronOre"] = 4, ["CopperOre"] = 5, ["Amber"] = 7, ["BismuthOre"] = 12, ["VerisiumOre"] = 22,
        ["RefinedIron"] = 16, ["RefinedCopper"] = 22, ["RefinedAmber"] = 30,
        ["RefinedBismuth"] = 50, ["RefinedVerisium"] = 90,
        ["Wheat"] = 12, ["Corn"] = 15, ["Pumpkin"] = 18,
        ["Globulora"] = 21, ["Orbisfera"] = 24,
    };

    // Prepare Shipment UI order differs from VillageResources.EntriesList:
    // ores, bars, crops, dust (not ores, crops, bars, dust).
    private static readonly Dictionary<string, int> ShipmentUiRowByResourceId = new()
    {
        ["IronOre"] = 0, ["CopperOre"] = 1, ["Amber"] = 2, ["BismuthOre"] = 3, ["VerisiumOre"] = 4,
        ["RefinedIron"] = 5, ["RefinedCopper"] = 6, ["RefinedAmber"] = 7,
        ["RefinedBismuth"] = 8, ["RefinedVerisium"] = 9,
        ["Wheat"] = 10, ["Corn"] = 11, ["Pumpkin"] = 12, ["Globulora"] = 13, ["Orbisfera"] = 14,
        ["MagicDust"] = 15,
    };

    private TimeCache<List<DrawItem>> _overlayCache;
    private bool _leftPanelRegistered;
    private Task _favouredFillTask;
    private string _favouredFillStatus = "";
    private List<QuotaLine> _motiAroQuota;
    private DateTime _lastMotiAroScan = DateTime.MinValue;
    private record DrawItem(string Text, Color Color, Color BackgroundColor);

    // ─────────────────────────────────────────────────────────────────────────
    // Lifecycle
    // ─────────────────────────────────────────────────────────────────────────

    public override bool Initialise()
    {
        try { GameController.LeftPanel?.WantUse(() => true); } catch { /* panel may not be ready yet */ }

        Settings.ExportWorkerStats.OnPressed += () =>
        {
            var text = "";
            foreach (var jobType in GameController.Game.Files.VillageJobTypes.EntriesList)
            {
                var workers = GameController.IngameState.IngameUi.VillageScreen.Workers
                    .Where(x => x.JobRanks.Count == 1 && x.JobRanks.Single().Key.Equals(jobType) ||
                                x.JobRanks.OrderByDescending(x => x.Value).Take(2).ToList() switch
                                {
                                    var l when l.Count >= 2 =>
                                        l[0].Key.Equals(jobType) && l[0].Value - l[1].Value >= 2,
                                    _ => false,
                                }).ToList();
                text += $"{jobType.Id} {{{string.Join(",", workers.Select(w =>
                    $"{{{GameController.Game.Files.VillageJobSkillLevels.GetByLevel(w.JobRanks[jobType]).Speed},{w.WagePerHour}}}"))}}}\n";
            }
            ImGui.SetClipboardText(text);
        };

        // Cache overlay items; factory is guarded so it never propagates exceptions
        // (TimeCache returns null/default on throw, which crashes the foreach caller).
        _overlayCache = new TimeCache<List<DrawItem>>(() =>
        {
            try
            {
                var vs  = GameController.IngameState.IngameUi.VillageScreen;
                var zlr = vs?.ZoneLoadResources;
                int gold = Settings.ShowProjectedCurrentGold
                    ? (vs?.CurrentGold ?? 0)
                    : (zlr?.Gold ?? 0);
                return ComputeStatusOverlayItems(vs, gold);
            }
            catch
            {
                return [];
            }
        }, (long)(Settings.StatusOverlayUpdatePeriod.Value * 1000));

        Settings.StatusOverlayUpdatePeriod.OnValueChanged +=
            (_, f) => _overlayCache.NewTime((long)(f * 1000));

        return true;
    }

    public override Job Tick() => null;

    // ─────────────────────────────────────────────────────────────────────────
    // Main Render
    // ─────────────────────────────────────────────────────────────────────────

    public override void Render()
    {
        if (Settings.ToggleWindowHotkey.PressedOnce())
            Settings.WindowShown = !Settings.WindowShown;

        var vs  = GameController.IngameState.IngameUi.VillageScreen;
        var zlr = vs?.ZoneLoadResources;

        if (Settings.WindowShown && zlr?.Resources is { Count: > 0 })
        {
            var open = ImGui.Begin("Village Manager");
            try
            {
                if (open)
                {
                    var gold = Settings.ShowProjectedCurrentGold ? vs.CurrentGold : zlr.Gold;
                    RenderUpgradesPanel(vs, gold);
                    RenderResourcesPanel(vs, gold);
                    RenderActionsPanel(vs);
                    RenderWorkersPanel(vs);
                }
            }
            catch (Exception ex)
            {
                ImGui.TextColored(ColRed, $"Error: {ex.Message}");
            }
            finally
            {
                ImGui.End();
            }
        }

        if (Settings.ShowStatusOverlay)
            ShowStatusOverlay();

        if (Settings.ShowWorkerUpgradeTips)
            RenderWorkerTips(vs);

        CaptureMotiAroQuotaFromUi();
        RenderHarbourAdvisor(vs);
        RenderPortQuotaStatusWindow(vs);
    }

    // ─────────────────────────────────────────────────────────────────────────
    // Panel: Upgrades
    // ─────────────────────────────────────────────────────────────────────────

    private void RenderUpgradesPanel(VillageScreen vs, int gold)
    {
        if (!Settings.ShowUpgrades) return;
        if (!ImGui.TreeNodeEx("Upgrades", ImGuiTreeNodeFlags.DefaultOpen)) return;

        try
        {
            var resources = vs.ZoneLoadResources.Resources;

            if (GameController.Player?.GetComponent<Player>() is { } player)
            {
                try
                {
                    var nextTiers = player.VillageUpgrades
                        .Where(x => !x.Value && x.Key?.Category != null)
                        .GroupBy(x => x.Key.Category.Id)
                        .Select(x => x.MinBy(y => y.Key.Tier))
                        .Where(x => x.Key?.Category != null)
                        .ToList();

                    foreach (var tier in nextTiers)
                    {
                        ImGui.Separator();
                        ImGui.TextColored(Col(0.95f, 0.75f, 0.2f), $"  {tier.Key.Category.Id}");

                        foreach (var req in tier.Key.RequiredResources ?? [])
                        {
                            var have = resources.GetValueOrDefault(req.Item1);
                            bool ok  = req.Item2 <= have;
                            var resName = req.Item1?.Export?.Name ?? req.Item1?.Id ?? "?";
                            ImGui.TextColored(ok ? ColGreen : ColRed,
                                $"    {(ok ? "[OK]" : "[  ]")}  {resName}:  {have:N0} / {req.Item2:N0}");
                        }

                        bool goldOk = tier.Key.RequiredGold <= gold;
                        ImGui.TextColored(goldOk ? ColGreen : ColRed,
                            $"    {(goldOk ? "[OK]" : "[  ]")}  Gold:  {gold:N0} / {tier.Key.RequiredGold:N0}");
                    }
                }
                catch
                {
                    ImGui.TextColored(Col(0.6f, 0.6f, 0.6f), "(upgrades loading...)");
                }
            }

            ImGui.Separator();
        }
        finally
        {
            ImGui.TreePop();
        }
    }

    // ─────────────────────────────────────────────────────────────────────────
    // Panel: Resources
    // ─────────────────────────────────────────────────────────────────────────

    private void RenderResourcesPanel(VillageScreen vs, int gold)
    {
        if (!Settings.ShowResources) return;
        if (!ImGui.TreeNodeEx("Resources", ImGuiTreeNodeFlags.DefaultOpen)) return;

        try
        {
            var resources = vs.ZoneLoadResources.Resources;
            ImGui.Separator();

            // Gold runway bar
            var wage    = vs.TotalWagePerHour;
            var runwayH = wage > 0 ? gold / (float)wage : float.MaxValue;
            var runCol  = runwayH switch
            {
                > 48f => ColGreen,
                > 12f => Col(1f, 0.85f, 0.2f),
                > 4f  => Col(1f, 0.5f, 0.15f),
                _     => ColRed,
            };

            // Wage = gold/h the city pays each worker per hour
            ImGui.TextColored(Col(1f, 0.9f, 0.25f), "Gold:");
            ImGui.SameLine();
            ImGui.TextColored(runCol, $"{gold:N0}");
            ImGui.SameLine();
            ImGui.TextColored(Col(0.65f, 0.65f, 0.65f), $"  Total wages: -{wage}/h");

            if (runwayH < float.MaxValue)
            {
                var span = TimeSpan.FromHours(runwayH);
                ImGui.SameLine();
                ImGui.TextColored(runCol, $"  Runway: {span:hh\\:mm}h");
                ImGui.PushStyleColor(ImGuiCol.PlotHistogram, runCol);
                ImGui.ProgressBar(Math.Clamp(runwayH / 72f, 0f, 1f), new Vector2(-1, 6), "");
                ImGui.PopStyleColor();
            }

            ImGui.Spacing();

            if (ImGui.BeginTable("res_tbl", 2,
                    ImGuiTableFlags.Borders | ImGuiTableFlags.RowBg | ImGuiTableFlags.SizingStretchProp))
            {
                ImGui.TableSetupColumn("Resource", ImGuiTableColumnFlags.WidthStretch);
                ImGui.TableSetupColumn("Amount",   ImGuiTableColumnFlags.WidthFixed, 70);
                ImGui.TableHeadersRow();

                foreach (var r in resources)
                {
                    if (r.Value == 0 && !Settings.ShowEmptyResources) continue;
                    var col = (r.Value == 0 && Settings.ShowEmptyResourcesInColor)
                        ? Col(0.45f, 0.45f, 0.45f)
                        : Col(0.9f, 0.9f, 0.9f);
                    ImGui.TableNextRow();
                    ImGui.TableNextColumn();
                    ImGui.TextColored(col, r.Key.Export?.Name ?? r.Key.Id);
                    ImGui.TableNextColumn();
                    ImGui.TextColored(col, $"{r.Value}");
                }

                ImGui.EndTable();
            }

            ImGui.Separator();
        }
        finally
        {
            ImGui.TreePop();
        }
    }

    // ─────────────────────────────────────────────────────────────────────────
    // Panel: Actions
    // ─────────────────────────────────────────────────────────────────────────

    private void RenderActionsPanel(VillageScreen vs)
    {
        if (!Settings.ShowActions) return;
        if (!ImGui.TreeNodeEx("Actions", ImGuiTreeNodeFlags.DefaultOpen)) return;

        try
        {
            ImGui.Separator();

            if (vs.RemainingShipmentTimes is { Count: > 0 } times)
            {
                for (int i = 0; i < times.Count; i++)
                {
                    var t = times[i];
                    if (t <= TimeSpan.Zero)
                        ImGui.TextColored(ColGreen, $"  [>>] Ship #{i + 1}: ARRIVED!");
                    else if (t.TotalMinutes < 30)
                        ImGui.TextColored(Col(1f, 0.6f, 0.1f), $"  [..] Ship #{i + 1}: {t:hh\\:mm\\:ss}  < 30min");
                    else
                        ImGui.TextColored(Col(0.75f, 0.85f, 0.95f), $"  [  ] Ship #{i + 1}: {t:hh\\:mm\\:ss}");
                }
            }
            else
            {
                ImGui.TextColored(Col(0.5f, 0.5f, 0.5f), "  No active ships.");
            }

            var dt = vs.RemainingDisenchantmentTime;
            if (dt <= TimeSpan.Zero)
                ImGui.TextColored(ColRed, "  [!!] Disenchantment: EMPTY!");
            else if (dt.TotalMinutes < 30)
                ImGui.TextColored(Col(1f, 0.6f, 0.1f), $"  [..] Disenchantment: {dt:hh\\:mm\\:ss}  < 30min");
            else
                ImGui.TextColored(Col(0.75f, 0.85f, 0.95f), $"  [  ] Disenchantment: {dt:hh\\:mm\\:ss}");

            ImGui.Separator();
        }
        finally
        {
            ImGui.TreePop();
        }
    }

    // ─────────────────────────────────────────────────────────────────────────
    // Panel: Workers overview with profitability scores
    // ─────────────────────────────────────────────────────────────────────────

    private void RenderWorkersPanel(VillageScreen vs)
    {
        if (!Settings.ShowWorkerStats) return;
        if (!ImGui.TreeNodeEx("Workers", ImGuiTreeNodeFlags.None)) return;

        try
        {
            ImGui.Separator();

            // Legend
            ImGui.TextColored(Col(0.6f, 0.85f, 1f),
                "Wage = gold/h the city pays that worker every hour.");
            ImGui.TextColored(Col(0.6f, 0.85f, 1f),
                "Efficiency = speed / wage.  Higher = cheaper per work unit.");
            ImGui.TextColored(Col(0.6f, 0.6f, 0.6f),
                "Color: green >+10% avg | yellow +-10% | red <-10%");
            ImGui.Spacing();

            var byJob = vs.Workers
                .Where(x => x.Job?.Type != null && x.Job.Type.Id != "Idling")
                .GroupBy(x => x.Job.Type.Id)
                .OrderBy(g => g.Key);

            foreach (var grp in byJob)
            {
                if (!ImGui.TreeNodeEx(grp.Key, ImGuiTreeNodeFlags.None)) continue;

                try
                {
                    if (ImGui.BeginTable($"wt_{grp.Key}", 5,
                            ImGuiTableFlags.Borders | ImGuiTableFlags.RowBg | ImGuiTableFlags.SizingStretchProp))
                    {
                        ImGui.TableSetupColumn("Name",         ImGuiTableColumnFlags.WidthStretch);
                        ImGui.TableSetupColumn("Wage/h",       ImGuiTableColumnFlags.WidthFixed, 80);
                        ImGui.TableSetupColumn("Rank",         ImGuiTableColumnFlags.WidthFixed, 40);
                        ImGui.TableSetupColumn("Speed",        ImGuiTableColumnFlags.WidthFixed, 50);
                        ImGui.TableSetupColumn("Eff. (%avg)",  ImGuiTableColumnFlags.WidthFixed, 90);
                        ImGui.TableHeadersRow();
                        if (ImGui.IsItemHovered())
                            ImGui.SetTooltip(
                                "Efficiency = speed / wage/h.\n" +
                                "Shown as % vs market average for this job.\n" +
                                "+10% = 10% cheaper per work unit than average.\n" +
                                "Green >+10% | Yellow +-10% | Red <-10%");

                        float avgWPS = AvgGphPerSpeedUnit.GetValueOrDefault(grp.Key, 1f);

                        var rows = grp.Select(w =>
                        {
                            var rank = w.JobRanks.GetValueOrDefault(w.Job.Type, 0);
                            var spd  = GameController.Files.VillageJobSkillLevels.GetByLevel(rank).Speed;
                            float eff    = w.WagePerHour > 0 ? spd / (float)w.WagePerHour : 0f;
                            float avgEff = avgWPS > 0 ? 1f / avgWPS : 0f;
                            float rel    = avgEff > 0 ? eff / avgEff : 1f;
                            return (w, rank, spd, eff, rel);
                        }).OrderByDescending(x => x.eff).ToList();

                        foreach (var (w, rank, spd, eff, rel) in rows)
                        {
                            var effCol = EffCol(rel);
                            ImGui.TableNextRow();
                            ImGui.TableNextColumn(); ImGui.Text(w.WorkerName);
                            ImGui.TableNextColumn(); ImGui.Text($"{w.WagePerHour} g/h");
                            ImGui.TableNextColumn(); ImGui.Text($"{rank}");
                            ImGui.TableNextColumn(); ImGui.Text($"{spd}");
                            ImGui.TableNextColumn();
                            ImGui.TextColored(effCol, $"{(rel - 1) * 100:+0.0;-0.0;0}%");
                        }

                        ImGui.EndTable();
                    }
                }
                finally
                {
                    ImGui.TreePop();
                }
            }

            ImGui.Separator();
        }
        finally
        {
            ImGui.TreePop();
        }
    }

    // ─────────────────────────────────────────────────────────────────────────
    // Panel: Ship Strategy Checker
    // ─────────────────────────────────────────────────────────────────────────

    private void RenderShipStrategyPanel(VillageScreen vs)
    {
        var resources = vs.ZoneLoadResources?.Resources;
        if (resources == null) return;
        if (!ImGui.TreeNodeEx("Ship Strategy", ImGuiTreeNodeFlags.DefaultOpen)) return;

        try
        {
            ImGui.Separator();
            ImGui.TextColored(Col(0.85f, 0.75f, 0.3f), "  Goal: send bars + dust for max reward.");
            ImGui.TextColored(Col(0.65f, 0.65f, 0.65f),
                $"  Optimal: {Settings.OptimalShipCount.Value} ships x {Settings.OptimalSailorsPerShip.Value} sailors");
            ImGui.TextColored(Col(0.65f, 0.65f, 0.65f),
                $"  Target shipment value: {Settings.TargetShipmentValue.Value / 1_000_000f:F0}M");
            ImGui.Spacing();

            // Worker allocation
            var jobCounts = vs.Workers
                .Where(x => x.Job?.Type != null && x.Job.Type.Id != "Idling")
                .GroupBy(x => x.Job.Type.Id)
                .ToDictionary(g => g.Key, g => g.Count());

            int sailors      = jobCounts.GetValueOrDefault("Shipping", 0);
            int miners       = jobCounts.GetValueOrDefault("Mining", 0);
            int smelters     = jobCounts.GetValueOrDefault("Smelting", 0);
            int disenchanters= jobCounts.GetValueOrDefault("Disenchanting", 0);

            int optSailors  = Settings.OptimalShipCount.Value * Settings.OptimalSailorsPerShip.Value;
            int optMiners   = Settings.OptimalMiners.Value;
            int optSmelters = Settings.OptimalSmelters.Value;

            ImGui.TextColored(Col(0.9f, 0.9f, 0.9f), "  Worker allocation:");
            DrawWorkerAllocationRow("  Sailors     ", sailors,       optSailors);
            DrawWorkerAllocationRow("  Miners      ", miners,        optMiners);
            DrawWorkerAllocationRow("  Smelters    ", smelters,      optSmelters);
            DrawWorkerAllocationRow("  Disenchanter", disenchanters, 1);

            ImGui.Spacing();

            // ── Bars and dust inventory ──────────────────────────────────────────
            ImGui.TextColored(Col(0.9f, 0.9f, 0.9f), "  Shipment inventory:");
            int totalBars = 0, totalDust = 0;

            foreach (var kvp in resources)
            {
                var name  = kvp.Key.Export?.Name ?? kvp.Key.Id;
                var id    = kvp.Key.Id ?? "";
                bool isBar  = BarKeywords.Any(k => name.Contains(k, StringComparison.OrdinalIgnoreCase)
                                                || id.Contains(k, StringComparison.OrdinalIgnoreCase));
                bool isDust = DustKeywords.Any(k => name.Contains(k, StringComparison.OrdinalIgnoreCase)
                                                 || id.Contains(k, StringComparison.OrdinalIgnoreCase));
                if (isBar)
                {
                    totalBars += kvp.Value;
                    ImGui.TextColored(kvp.Value > 0 ? ColGreen : Col(0.5f, 0.5f, 0.5f),
                        $"    {name}: {kvp.Value:N0}  [bar – x5 value]");
                }
                else if (isDust)
                {
                    totalDust += kvp.Value;
                    ImGui.TextColored(kvp.Value > 0 ? Col(0.5f, 0.9f, 1f) : Col(0.5f, 0.5f, 0.5f),
                        $"    {name}: {kvp.Value:N0}  [dust – boosts rewards]");
                }
            }

            // ── Port request countdown: how many bars/dust still needed ──────────
            {
                int barsNeeded = 0, dustNeeded = 0;
                foreach (var portGroup in vs.PortRequests ?? [])
                {
                    foreach (var req in portGroup?.Requests ?? [])
                    {
                        if (req == null) continue;
                        var rname = req.ResourceType?.Name ?? "";
                        var rid   = req.ResourceType?.Id   ?? "";
                        int rem   = Math.Max(0, req.RequestedAmount - req.DeliveredAmount);
                        if (BarKeywords.Any(k  => rname.Contains(k, StringComparison.OrdinalIgnoreCase)
                                              || rid.Contains(k, StringComparison.OrdinalIgnoreCase)))
                            barsNeeded += rem;
                        else if (DustKeywords.Any(k => rname.Contains(k, StringComparison.OrdinalIgnoreCase)
                                                   || rid.Contains(k, StringComparison.OrdinalIgnoreCase)))
                            dustNeeded += rem;
                    }
                }

                if (barsNeeded > 0 || dustNeeded > 0)
                {
                    ImGui.Spacing();
                    ImGui.TextColored(Col(0.95f, 0.85f, 0.4f), "  Port fill status (all active ships):");

                    if (barsNeeded > 0)
                    {
                        int total    = totalBars + barsNeeded;   // have + still needed
                        float frac   = total > 0 ? Math.Clamp(totalBars / (float)total, 0f, 1f) : 1f;
                        bool ready   = totalBars >= barsNeeded;
                        var barCol   = ready ? ColGreen : ColRed;
                        int shortBy  = Math.Max(0, barsNeeded - totalBars);
                        ImGui.TextColored(barCol,
                            ready
                                ? $"  Bars: {totalBars:N0} / {barsNeeded:N0} needed  [READY]"
                                : $"  Bars: {totalBars:N0} / {barsNeeded:N0} needed  (short {shortBy:N0})");
                        ImGui.PushStyleColor(ImGuiCol.PlotHistogram, barCol);
                        ImGui.ProgressBar(frac, new Vector2(-1, 8),
                            ready ? "READY" : $"{totalBars}/{barsNeeded}");
                        ImGui.PopStyleColor();
                    }

                    if (dustNeeded > 0)
                    {
                        int total   = totalDust + dustNeeded;
                        float frac  = total > 0 ? Math.Clamp(totalDust / (float)total, 0f, 1f) : 1f;
                        bool ready  = totalDust >= dustNeeded;
                        var dustCol = ready ? ColGreen : Col(0.5f, 0.9f, 1f);
                        int shortBy = Math.Max(0, dustNeeded - totalDust);
                        ImGui.TextColored(ready ? dustCol : ColRed,
                            ready
                                ? $"  Dust: {totalDust:N0} / {dustNeeded:N0} needed  [READY]"
                                : $"  Dust: {totalDust:N0} / {dustNeeded:N0} needed  (short {shortBy:N0})");
                        ImGui.PushStyleColor(ImGuiCol.PlotHistogram, ready ? dustCol : ColRed);
                        ImGui.ProgressBar(frac, new Vector2(-1, 8),
                            ready ? "READY" : $"{totalDust}/{dustNeeded}");
                        ImGui.PopStyleColor();
                    }
                }
                else if (totalBars > 0 || totalDust > 0)
                {
                    ImGui.Spacing();
                    if (totalBars > 0)
                        ImGui.TextColored(ColGreen, $"  Total bars: {totalBars:N0}  -> ready to load!");
                    if (totalDust > 0)
                        ImGui.TextColored(Col(0.5f, 0.9f, 1f), $"  Total dust: {totalDust:N0}  -> add to ship!");
                }
            }

            // ── Tips ─────────────────────────────────────────────────────────────
            ImGui.Spacing();
            ImGui.Separator();
            ImGui.TextColored(Col(0.9f, 0.7f, 0.2f), "  Tips:");

            if (sailors > optSailors)
                ImGui.TextColored(ColRed,
                    $"  [!] Too many sailors ({sailors}/{optSailors}). Move excess to mining/smelting.");
            else if (sailors < optSailors)
                ImGui.TextColored(Col(1f, 0.8f, 0.3f),
                    $"  [~] Sailors: {sailors}/{optSailors} (want {optSailors}).");
            else
                ImGui.TextColored(ColGreen, $"  [OK] Sailors: {sailors}/{optSailors}");

            if (miners < optMiners)
                ImGui.TextColored(Col(1f, 0.8f, 0.3f),
                    $"  [~] Miners: {miners}/{optMiners}. More miners = more ore.");
            else
                ImGui.TextColored(ColGreen, $"  [OK] Miners: {miners}/{optMiners}");

            if (smelters < optSmelters)
                ImGui.TextColored(Col(1f, 0.8f, 0.3f),
                    $"  [~] Smelters: {smelters}/{optSmelters}. Smelters convert ore -> bars (5x value).");
            else
                ImGui.TextColored(ColGreen, $"  [OK] Smelters: {smelters}/{optSmelters}");

            if (disenchanters == 0)
                ImGui.TextColored(ColRed, "  [!] No disenchanter — dust greatly boosts rewards.");
            else
                ImGui.TextColored(ColGreen, $"  [OK] Disenchanter: {disenchanters}");

            if (totalBars == 0)
                ImGui.TextColored(ColRed, "  [!] No bars — ship bars not raw ore (~5x value).");

            if (totalDust == 0)
                ImGui.TextColored(ColRed, "  [!] No thaumaturgic dust — add to ship for better rewards.");

            if (vs.RemainingShipmentTimes is { Count: > 0 })
                ImGui.TextColored(Col(0.65f, 0.65f, 0.65f),
                    $"  Ships in transit: {vs.RemainingShipmentTimes.Count}");

            ImGui.Separator();
        }
        finally
        {
            ImGui.TreePop();
        }
    }

    private static void DrawWorkerAllocationRow(string label, int have, int want)
    {
        var col  = have >= want     ? ColGreen
                 : have >= want - 1 ? Col(1f, 0.85f, 0.2f)
                 :                    ColRed;
        ImGui.TextColored(col, $"{label}: {have}/{want}");
        float frac = want > 0 ? Math.Clamp(have / (float)want, 0f, 1f) : 1f;
        ImGui.PushStyleColor(ImGuiCol.PlotHistogram, col);
        ImGui.ProgressBar(frac, new Vector2(-1, 6), "");
        ImGui.PopStyleColor();
    }

    // ─────────────────────────────────────────────────────────────────────────
    // Status overlay (left panel)
    // ─────────────────────────────────────────────────────────────────────────

    private List<DrawItem> ComputeStatusOverlayItems(VillageScreen vs, int gold)
    {
        var result = new List<DrawItem>();

        if (vs == null) return result;

        if (Settings.ShowActions)
        {
            if (vs.RemainingShipmentTimes is { Count: > 0 })
                foreach (var t in vs.RemainingShipmentTimes)
                    result.Add(t <= TimeSpan.Zero
                        ? new DrawItem("SHIPMENT HERE!", Settings.GoodColor, Color.Black)
                        : new DrawItem($"Shipment {t:hh\\:mm}", Settings.NeutralColor, Color.Black));

            result.Add(vs.RemainingDisenchantmentTime <= TimeSpan.Zero
                ? new DrawItem("DISENCHANTMENT EMPTY!", Settings.BadColor, Color.Black)
                : new DrawItem($"Disenchantment {vs.RemainingDisenchantmentTime:hh\\:mm}",
                    Settings.NeutralColor, Color.Black));
        }

        if (Settings.ShowResources)
        {
            var wage    = vs.TotalWagePerHour;
            var runwayH = wage > 0 ? gold / (float)wage : float.MaxValue;
            var runStr  = runwayH < float.MaxValue
                ? TimeSpan.FromHours(runwayH).ToString("hh\\:mm")
                : "inf";

            // Visual separator between ship/disenchant lines and the gold line
            if (result.Count > 0)
                result.Add(new DrawItem("--------------------", new Color(60, 60, 60), Color.Black));

            bool critical = runwayH < 4f;
            var runColor = runwayH switch
            {
                > 48f => Settings.GoodColor.Value,
                > 12f => new Color(255, 220, 50),
                > 4f  => new Color(255, 140, 40),
                _     => Settings.BadColor.Value,
            };
            var bgColor = critical ? new Color(70, 0, 0) : Color.Black;
            var prefix  = critical ? "[!!] " : "";

            result.Add(new DrawItem(
                $"{prefix}{gold:N0} gold  -{wage}/h  [{runStr}]",
                runColor,
                bgColor));
        }

        return result;
    }

    private void ShowStatusOverlay()
    {
        if (_overlayCache == null) return;
        var items = _overlayCache.Value;
        if (items == null || items.Count == 0) return;

        if (GameController.LeftPanel == null) return;

        // Lazily register with LeftPanel in case it wasn't ready during Initialise()
        if (!_leftPanelRegistered)
        {
            try { GameController.LeftPanel.WantUse(() => true); _leftPanelRegistered = true; } catch { }
        }

        var position = GameController.LeftPanel.StartDrawPointNum;
        var maxW = new[]
        {
            Graphics.MeasureText("SHIPMENT 00:00!"),
            Graphics.MeasureText("DISENCHANTMENT EMPTY!"),
            Graphics.MeasureText("99999 gold (-99999/h) [00:00]"),
        }.MaxBy(x => x.X);

        var pos = position - maxW with { Y = 0 };
        pos.X += Settings.StatusOverlayXOffset;
        pos.Y += Settings.StatusOverlayYOffset;

        foreach (var item in items)
        {
            var sz = Graphics.DrawTextWithBackground(item.Text, pos, item.Color, item.BackgroundColor);
            position.Y += sz.Y;
            pos.Y      += sz.Y;
        }

        GameController.LeftPanel.StartDrawPointNum = position;
    }

    // ─────────────────────────────────────────────────────────────────────────
    // Swap suggestion record
    //   Replace   = name of the currently assigned worker to remove
    //   Candidate = name of the better available/offered worker to hire
    //   JobId     = the job for which the swap is recommended
    //   Saving    = estimated gold/h saved per work-unit after the swap
    // ─────────────────────────────────────────────────────────────────────────
    private record SwapSuggestion(
        string Replace, string Candidate, string JobId, float Saving);

    /// <summary>Safely reads WorkerName; returns null if the element is stale or throws.</summary>
    private static string TryName(Func<string> getter)
    {
        try { return getter(); } catch { return null; }
    }

    /// <summary>
    /// Converts a raw element list into a deduplicated (element, name) list,
    /// skipping invisible elements and those whose name getter is null or throws.
    /// </summary>
    private static List<(T el, string name)> SafeNames<T>(
        IEnumerable<T> source, Func<T, string> nameGetter)
        where T : Element
    {
        return source
            .Where(x => x.IsVisible)
            .Select(x => (el: x, name: TryName(() => nameGetter(x))))
            .Where(t => t.name != null)
            .GroupBy(t => t.name)
            .Select(g => g.First())
            .ToList();
    }

    // ─────────────────────────────────────────────────────────────────────────
    // Worker upgrade tips
    //   Blue frame = best available candidate to assign
    //   Red  frame = assigned worker that should be replaced
    //   Arrow line = drawn from blue candidate toward red worker with swap info
    // ─────────────────────────────────────────────────────────────────────────

    private void RenderWorkerTips(VillageScreen vs)
    {
        if (vs == null) return;

        List<SwapSuggestion>  swapList         = [];

        // Only workers that have a valid assigned job
        var byJob = vs.Workers
            .Where(x => x.Job?.Type != null)
            .GroupBy(x => x.Job.Type)
            .ToDictionary(x => x.Key, x => x.ToList());

        // ── Recruitment panel ────────────────────────────────────────────────
        if (GameController.IngameState.IngameUi.VillageRecruitmentPanel is
            { IsVisible: true, OfferedWorkers: { } offered, CurrentWorkers: { } current })
        {
            DrawWorkerAdvisorLegend(GameController.IngameState.IngameUi.VillageRecruitmentPanel);
            var safeOffered = SafeNames(offered, x => x.WorkerName);
            var safeCurrent = SafeNames(current, x => x.WorkerName);
            var nameToOffered = safeOffered.ToDictionary(t => t.name, t => t.el);
            var nameToCurrent = safeCurrent.ToDictionary(t => t.name, t => t.el);

            foreach (var (el, w) in safeOffered
                         .Join(vs.WorkersForSale, t => t.name, w => w.WorkerName, (t, w) => (t.el, w)))
            {
                EvaluateWorkerSwaps(byJob, w, swapList);
                ShowWorkerTip(byJob, w, el, null, [], null, null, false);
            }

            foreach (var (el, w) in safeCurrent
                         .Join(vs.Workers, t => t.name, w => w.WorkerName, (t, w) => (t.el, w)))
                ShowWorkerTip(byJob, w, el, w.Job?.Type, [], null, null, false);

            var selectedSwaps = SelectBestSwaps(swapList);

            // Red frame on current workers to replace
            foreach (var (el, name) in safeCurrent.Where(t => selectedSwaps.Any(s => s.Replace == t.name)))
                DrawWorkerCardFrame(el, Settings.BadColor);

            // Blue = hire/assign this worker.
            foreach (var (el, name) in safeOffered.Where(t => swapList.Any(s => s.Candidate == t.name)))
                DrawWorkerCardFrame(el, Settings.BestCandidateColor);

            DrawSwapArrows(selectedSwaps, nameToOffered, nameToCurrent);
        }

        // ── Management panel ─────────────────────────────────────────────────
        if (GameController.IngameState.IngameUi.VillageWorkerManagementPanel is
            { IsVisible: true, AvailableWorkers: { } avail, AssignedWorkers: { } assigned })
        {
            DrawWorkerAdvisorLegend(GameController.IngameState.IngameUi.VillageWorkerManagementPanel);
            var safeAvail    = SafeNames(avail,    x => x.WorkerName);
            var safeAssigned = SafeNames(assigned, x => x.WorkerName);
            var nameToAvail    = safeAvail.ToDictionary(t => t.name, t => t.el);
            var nameToAssigned = safeAssigned.ToDictionary(t => t.name, t => t.el);

            foreach (var (el, w) in safeAvail
                         .Join(vs.Workers, t => t.name, w => w.WorkerName, (t, w) => (t.el, w)))
            {
                EvaluateWorkerSwaps(byJob, w, swapList);
                ShowWorkerTip(byJob, w, el, w.Job?.Type, [], null, null, false);
            }

            foreach (var (el, w) in safeAssigned
                         .Join(vs.Workers, t => t.name, w => w.WorkerName, (t, w) => (t.el, w)))
                ShowWorkerTip(byJob, w, el, w.Job?.Type, [], null, null, false);

            var selectedSwaps = SelectBestSwaps(swapList);

            // Red frame on assigned workers to replace
            foreach (var (el, name) in safeAssigned.Where(t => selectedSwaps.Any(s => s.Replace == t.name)))
                DrawWorkerCardFrame(el, Settings.BadColor);

            // Blue = assign this worker.
            foreach (var (el, name) in safeAvail.Where(t => swapList.Any(s => s.Candidate == t.name)))
                DrawWorkerCardFrame(el, Settings.BestCandidateColor);

            // Draw swap arrows: avail (blue) → assigned (red)
            DrawSwapArrows(selectedSwaps, nameToAvail, nameToAssigned);
        }
    }

    private void DrawWorkerAdvisorLegend(Element panel)
    {
        var rect = panel.GetClientRectCache;
        var position = new Vector2(rect.Left + 24, rect.Top + 18);
        Graphics.DrawTextWithBackground(
            "BLUE = IMPROVES COST EFFICIENCY   |   RED = SELECTED WORKER TO REPLACE",
            position, Settings.BestCandidateColor, Color.Black);
        Graphics.DrawTextWithBackground(
            "LINE = BEST ONE-TO-ONE SWAP",
            position + new Vector2(0, 22), Settings.BestCandidateColor, Color.Black);
    }

    private void DrawWorkerCardFrame(Element element, Color color)
    {
        var rect = element.GetClientRectCache;
        var screen = ImGui.GetIO().DisplaySize;
        if (rect.Width < 180 || rect.Width > 900 || rect.Height < 70 || rect.Height > 350) return;
        if (rect.Left < 0 || rect.Top < 0 || rect.Right > screen.X || rect.Bottom > screen.Y) return;
        Graphics.DrawFrame(rect, color, 4);
    }

    private void EvaluateWorkerSwaps(
        Dictionary<VillageJobType, List<VillageWorker>> existingByJob,
        BaseVillageWorker candidate,
        List<SwapSuggestion> swaps)
    {
        foreach (var (jobType, candidateRank) in candidate.JobRanks)
        {
            if (!existingByJob.TryGetValue(jobType, out var assigned)) continue;
            var candidateSpeed = GameController.Files.VillageJobSkillLevels.GetByLevel(candidateRank).Speed;
            if (candidateSpeed <= 0) continue;
            var candidateCost = candidate.WagePerHour / (float)candidateSpeed;

            var replacement = assigned
                .Where(w => w.WorkerName != candidate.WorkerName)
                .Select(w =>
                {
                    var rank = w.JobRanks.GetValueOrDefault(jobType, 0);
                    var speed = GameController.Files.VillageJobSkillLevels.GetByLevel(rank).Speed;
                    var cost = speed > 0 ? w.WagePerHour / (float)speed : float.MaxValue;
                    var saving = speed > 0 ? (cost - candidateCost) * speed : 0f;
                    return (Worker: w, Rank: rank, Saving: saving);
                })
                .Where(x => candidateRank >= x.Rank && x.Saving >= 1f)
                .OrderByDescending(x => x.Saving)
                .FirstOrDefault();

            if (replacement.Worker == null) continue;
            swaps.Add(new SwapSuggestion(
                replacement.Worker.WorkerName,
                candidate.WorkerName,
                jobType.Id,
                replacement.Saving));
        }
    }

    private static List<SwapSuggestion> SelectBestSwaps(IEnumerable<SwapSuggestion> swaps)
    {
        var result = new List<SwapSuggestion>();
        var usedCandidates = new HashSet<string>();
        var usedWorkers = new HashSet<string>();
        foreach (var swap in swaps.OrderByDescending(x => x.Saving))
        {
            if (!usedCandidates.Add(swap.Candidate) || !usedWorkers.Add(swap.Replace)) continue;
            result.Add(swap);
        }
        return result;
    }

    // Draw a line from the candidate (blue) card to the worker-to-replace (red) card,
    // with a mid-point label showing what job and how much is saved.
    private void DrawSwapArrows<TCand, TRepl>(
        List<SwapSuggestion>          swaps,
        Dictionary<string, TCand>     candidateElements,
        Dictionary<string, TRepl>     replaceElements)
        where TCand : Element
        where TRepl : Element
    {
        // Keep only the best swap per "replace" target (highest saving)
        var best = swaps
            .GroupBy(s => s.Replace)
            .Select(g => g.MaxBy(s => s.Saving))
            .Where(s => s != null)
            .ToList();

        foreach (var s in best)
        {
            if (!candidateElements.TryGetValue(s.Candidate, out var candEl)) continue;
            if (!replaceElements.TryGetValue(s.Replace,    out var replEl)) continue;

            var candRect = candEl.GetClientRectCache;
            var replRect = replEl.GetClientRectCache;

            // Short connection across the gap: red worker -> green replacement.
            var from = new Vector2(replRect.Right, replRect.Center.Y);
            var to   = new Vector2(candRect.Left, candRect.Center.Y);
            var mid  = (from + to) / 2f;

            // Arrow line
            if (!IsWorkerCardVisible(candRect) || !IsWorkerCardVisible(replRect)) continue;
            Graphics.DrawLine(from, to, 3f, Settings.BestCandidateColor);

            // Small dot endpoints
            Graphics.DrawCircleFilled(from, 5f, Settings.BadColor, 8);
            Graphics.DrawCircleFilled(to,   5f, Settings.BestCandidateColor, 8);

            // Mid-point label: job + saving
            var label = $"REPLACE: {s.Replace} -> {s.Candidate} | {s.JobId} | save ~{s.Saving:F0} gold/h";
            Graphics.DrawTextWithBackground(label, mid, Settings.BestCandidateColor, Color.Black);
        }
    }

    private static bool IsWorkerCardVisible(RectangleF rect)
    {
        var screen = ImGui.GetIO().DisplaySize;
        return rect.Width is >= 180 and <= 900 &&
               rect.Height is >= 70 and <= 350 &&
               rect.Left >= 0 && rect.Top >= 0 &&
               rect.Right <= screen.X && rect.Bottom <= screen.Y;
    }

    private void ShowWorkerTip(
        Dictionary<VillageJobType, List<VillageWorker>> existingByJob,
        BaseVillageWorker worker,
        Element workerEl,
        VillageJobType assignedJob,
        HashSet<string> workersToReplace,
        HashSet<string> bestCandidates = null,
        List<SwapSuggestion> swapList  = null,
        bool drawCardLabels = true)
    {
        List<Action> tips     = [];
        int indicatorLevel    = 0;   // 0=neutral 1=higher rank 2=better cost-efficiency
        string leftText       = string.Empty;

        var rankedRanks = worker.JobRanks.ToList();

        // Expected wage = market_rate_per_speed * this worker's speed in that job
        var expectedWage = rankedRanks
            .Where(x => AvgGphPerSpeedUnit.ContainsKey(x.Key.Id))
            .ToDictionary(
                r => r.Key,
                r => AvgGphPerSpeedUnit[r.Key.Id] *
                     GameController.Files.VillageJobSkillLevels.GetByLevel(r.Value).Speed);

        // ── Tooltip: expected wage table ─────────────────────────────────────
        if (expectedWage.Any())
        {
            tips.Add(() =>
            {
                ImGui.TextColored(Col(0.95f, 0.95f, 0.25f), "Expected wages:");
                ImGui.TextColored(Col(0.55f, 0.55f, 0.55f),
                    "Wage = gold/h paid by city per hour.");
                ImGui.TextColored(Col(0.55f, 0.55f, 0.55f),
                    "Efficiency = speed / wage  (higher = cheaper per work unit).");

                if (ImGui.BeginTable("exp_tbl", 4,
                        ImGuiTableFlags.Borders | ImGuiTableFlags.RowBg | ImGuiTableFlags.SizingFixedFit))
                {
                    ImGui.TableSetupColumn("Job");
                    ImGui.TableSetupColumn("Exp. wage");
                    ImGui.TableSetupColumn("Actual wage");
                    ImGui.TableSetupColumn("Eff. (%avg)");
                    ImGui.TableHeadersRow();

                    foreach (var skill in expectedWage.OrderByDescending(x => x.Value))
                    {
                        float avgWPS = AvgGphPerSpeedUnit.GetValueOrDefault(skill.Key.Id, 1f);
                        float spd    = avgWPS > 0 ? skill.Value / avgWPS : 0f;
                        float eff    = worker.WagePerHour > 0 ? spd / worker.WagePerHour : 0f;
                        float avgEff = avgWPS > 0 ? 1f / avgWPS : 0f;
                        float rel    = avgEff > 0 ? eff / avgEff : 1f;

                        ImGui.TableNextRow();
                        ImGui.TableNextColumn(); ImGui.Text(skill.Key.Id ?? "");
                        ImGui.TableNextColumn(); ImGui.Text($"{skill.Value:F0} g/h");
                        ImGui.TableNextColumn();
                        if (Equals(skill.Key, assignedJob))
                            ImGui.TextColored(Col(0.95f, 0.75f, 0.25f),
                                $"{worker.WagePerHour} g/h  <- current");
                        else
                            ImGui.TextColored(Col(0.5f, 0.5f, 0.5f), "-");
                        ImGui.TableNextColumn();
                        ImGui.TextColored(EffCol(rel), $"{(rel - 1) * 100:+0.0;-0.0;0}%");
                    }

                    ImGui.EndTable();
                }
            });
        }

        // ── Bad assignment detection ─────────────────────────────────────────
        if (rankedRanks.All(x => AvgGphPerSpeedUnit.ContainsKey(x.Key.Id)) && expectedWage.Any())
        {
            var maxSkill = expectedWage.MaxBy(x => x.Value);
            if (assignedJob != null && assignedJob.Id != "Idling" &&
                !Equals(maxSkill.Key, assignedJob) &&
                worker.WagePerHour > expectedWage.GetValueOrDefault(assignedJob, 0))
            {
                float overFactor = expectedWage[maxSkill.Key] /
                    expectedWage.GetValueOrDefault(assignedJob,
                        AvgGphPerSpeedUnit.GetValueOrDefault(assignedJob.Id, 1f));

                tips.Add(() =>
                {
                    ImGui.Separator();
                    ImGui.TextColored(ColRed, "BAD ASSIGNMENT!");
                    ImGui.TextColored(ColRed, $"  Assigned to: {assignedJob.Id}");
                    ImGui.TextColored(ColRed,
                        $"  But {maxSkill.Key.Id} skill inflates wage by ~{(overFactor - 1) * 100:F0}%");
                    ImGui.TextColored(ColRed, "  -> City pays for a skill you are not using!");
                });
                leftText += "\nBAD ASSIGN";
            }

            // Mkt: +X% = worker costs X% MORE than market rate for their best skill
            // Mkt: -X% = worker costs X% LESS than market rate (a bargain)
            leftText += $"\nMkt: {(worker.WagePerHour / maxSkill.Value - 1) * 100:+#;-#;0}%";
        }

        // ── Compare against existing workers ─────────────────────────────────
        string bestJobForLabel = null;   // track the job where this worker has the biggest advantage
        float  bestJobSaving   = 0f;

        foreach (var (candJobType, candRank) in worker.JobRanks.Where(x => !Equals(x.Key, assignedJob)))
        {
            var candSpeed = GameController.Files.VillageJobSkillLevels.GetByLevel(candRank).Speed;
            float candCPS = worker.WagePerHour / (float)candSpeed; // gold per speed unit (lower = better)

            var candidates = existingByJob.GetValueOrDefault(candJobType, [])
                .Where(x => x.JobRanks.GetValueOrDefault(candJobType, 0) <= candRank)
                .Select(w =>
                {
                    var rank  = w.JobRanks.GetValueOrDefault(candJobType, 0);
                    var spd   = GameController.Files.VillageJobSkillLevels.GetByLevel(rank).Speed;
                    float cps = w.WagePerHour / (float)spd;
                    // Estimated hourly saving while preserving the current
                    // worker's amount of output.
                    return (w, cps, rank, saving: (cps - candCPS) * spd);
                })
                .OrderByDescending(x => x.cps)
                .ToList();

            if (candidates.Count == 0) continue;

            var betterCost = candidates.Where(x => x.cps > candCPS).ToList();
            var betterRank = candidates.Where(x => x.cps <= candCPS && x.rank < candRank).ToList();

            if (betterCost.Count > 0)
            {
                // This incoming worker has lower cost-per-speed -> better value
                workersToReplace.Add(betterCost[0].w.WorkerName);
                bestCandidates?.Add(worker.WorkerName);
                indicatorLevel = Math.Max(indicatorLevel, 2);

                // Register swap suggestion: replace the worst (highest CPS) worker with this candidate
                float totalSavingHere = betterCost[0].saving;
                swapList?.Add(new SwapSuggestion(
                    Replace:   betterCost[0].w.WorkerName,
                    Candidate: worker.WorkerName,
                    JobId:     candJobType.Id,
                    Saving:    totalSavingHere));

                // Track which job has the biggest saving (for the card label)
                if (totalSavingHere > bestJobSaving)
                {
                    bestJobSaving   = totalSavingHere;
                    bestJobForLabel = candJobType.Id;
                }

                var capList = betterCost;
                var capType = candJobType;
                var capCPS  = candCPS;
                var capRank = candRank;
                tips.Add(() =>
                {
                    ImGui.Separator();
                    ImGui.TextColored(ColGreen,
                        $"++ BETTER at {capType.Id}: {capCPS:F2} g/work-unit (rank {capRank})");
                    ImGui.TextColored(Col(0.5f, 0.9f, 0.5f),
                        "   Lower cost per work unit than the workers listed below.");

                    if (ImGui.BeginTable($"bc_{capType.Id}", 5,
                            ImGuiTableFlags.Borders | ImGuiTableFlags.RowBg | ImGuiTableFlags.SizingFixedFit))
                    {
                        ImGui.TableSetupColumn("Replace");
                        ImGui.TableSetupColumn("g/work-unit");
                        ImGui.TableSetupColumn("Rank");
                        ImGui.TableSetupColumn("Wage/h");
                        ImGui.TableSetupColumn("Current job");
                        ImGui.TableHeadersRow();

                        foreach (var (vw, cps, rank, saving) in capList)
                        {
                            ImGui.TableNextRow();
                            ImGui.TableSetBgColor(ImGuiTableBgTarget.RowBg1,
                                ImGui.ColorConvertFloat4ToU32(new Vector4(0.5f, 0.1f, 0.1f, 0.35f)));
                            ImGui.TableNextColumn();
                            ImGui.TextColored(ColRed, vw.WorkerName);
                            ImGui.TableNextColumn();
                            ImGui.TextColored(ColRed, $"{cps:F2}");
                            ImGui.TableNextColumn(); ImGui.Text($"{rank}");
                            ImGui.TableNextColumn(); ImGui.Text($"{vw.WagePerHour}");
                            ImGui.TableNextColumn();
                            ImGui.Text(vw.Job.Name switch { "" => $"#{vw.Job.Discriminator}", var s => s });
                        }
                        ImGui.EndTable();
                    }

                    float totalSaving = capList.Max(x => x.saving);
                    if (totalSaving > 0)
                        ImGui.TextColored(ColGreen,
                            $"  Potential saving: ~{totalSaving:F0} g/h after swap");
                });
            }
            else if (betterRank.Count > 0)
            {
                workersToReplace.Add(betterRank[0].w.WorkerName);
                bestCandidates?.Add(worker.WorkerName);
                indicatorLevel = Math.Max(indicatorLevel, 1);

                // Rank-based swap suggestion (saving = 0 means no cost improvement, just higher rank)
                swapList?.Add(new SwapSuggestion(
                    Replace:   betterRank[0].w.WorkerName,
                    Candidate: worker.WorkerName,
                    JobId:     candJobType.Id,
                    Saving:    0f));

                var capList = betterRank;
                var capType = candJobType;
                var capRank = candRank;
                var capCPS  = candCPS;

                tips.Add(() =>
                {
                    ImGui.Separator();
                    ImGui.TextColored(Col(0.5f, 0.85f, 1f),
                        $"+ HIGHER RANK at {capType.Id}: rank {capRank} ({capCPS:F2} g/work-unit)");

                    if (ImGui.BeginTable($"hr_{capType.Id}", 5,
                            ImGuiTableFlags.Borders | ImGuiTableFlags.RowBg | ImGuiTableFlags.SizingFixedFit))
                    {
                        ImGui.TableSetupColumn("Replace");
                        ImGui.TableSetupColumn("g/work-unit");
                        ImGui.TableSetupColumn("Rank");
                        ImGui.TableSetupColumn("Wage/h");
                        ImGui.TableSetupColumn("Current job");
                        ImGui.TableHeadersRow();

                        foreach (var (vw, cps, rank, _) in capList)
                        {
                            ImGui.TableNextRow();
                            ImGui.TableNextColumn();
                            ImGui.TextColored(Col(0.5f, 0.75f, 1f), vw.WorkerName);
                            ImGui.TableNextColumn(); ImGui.Text($"{cps:F2}");
                            ImGui.TableNextColumn(); ImGui.Text($"{rank}");
                            ImGui.TableNextColumn(); ImGui.Text($"{vw.WagePerHour}");
                            ImGui.TableNextColumn();
                            ImGui.Text(vw.Job.Name switch { "" => $"#{vw.Job.Discriminator}", var s => s });
                        }
                        ImGui.EndTable();
                    }
                });
            }
        }

        // ── Draw indicator label on worker card ───────────────────────────────
        // Format: [indicator][bestJob]  then newline  [BAD ASSIGN]  [Mkt: ±X%]
        // "Mkt: +62%" = worker costs 62% MORE than market average for their best skill
        // "Mkt: -10%" = worker costs 10% LESS than market average (a bargain)
        if (!drawCardLabels)
        {
            indicatorLevel = 0;
            leftText = string.Empty;
        }
        var pos = workerEl.GetClientRectCache.TopLeft.ToVector2Num();
        switch (indicatorLevel)
        {
            case 2:
            {
                // ++ = better cost-efficiency; show which job this worker is best for
                var jobLabel = bestJobForLabel != null ? $" {bestJobForLabel}" : "";
                Graphics.DrawTextWithBackground($"++{jobLabel}{leftText}", pos,
                    Settings.GoodColor, FontAlign.Right, new Color(0, 25, 55));
                break;
            }
            case 1:
            {
                // +  = higher rank available
                var jobLabel = bestJobForLabel != null ? $" {bestJobForLabel}" : "";
                Graphics.DrawTextWithBackground($"+{jobLabel}{leftText}", pos,
                    new Color(100, 200, 255), FontAlign.Right, new Color(0, 30, 30));
                break;
            }
            default:
            {
                var txt = leftText.TrimStart('\n');
                if (string.IsNullOrEmpty(txt)) break;
                // Red tint background when BAD ASSIGN, plain black otherwise
                var bgCol = txt.Contains("BAD ASSIGN") ? new Color(55, 0, 0) : Color.Black;
                Graphics.DrawTextWithBackground(txt, pos, FontAlign.Right, bgCol);
                break;
            }
        }

        // ── Tooltip on hover ──────────────────────────────────────────────────
        if (tips.Any() && workerEl.GetClientRect().Contains(Input.MousePositionNum))
        {
            if (ImGui.BeginTooltip())
            {
                foreach (var tip in tips) tip();
                ImGui.EndTooltip();
            }
        }
    }

    // ─────────────────────────────────────────────────────────────────────────
    // Shipment screen overlay (port requests)
    // ─────────────────────────────────────────────────────────────────────────

    private void RenderHarbourAdvisor(VillageScreen vs)
    {
        if (!Settings.ShowHarbourAdvisor || vs?.ZoneLoadResources?.Resources == null) return;
        if (GameController.IngameState.IngameUi.VillageShipmentScreen is not { IsVisible: true }) return;

        ImGui.SetNextWindowSize(new Vector2(680, 700), ImGuiCond.FirstUseEver);
        var open = ImGui.Begin("Kingsmarch Shipping Advisor");
        try
        {
            if (!open) return;

            var strategy = Math.Clamp(Settings.ShippingStrategy.Value, 0, ShippingStrategyNames.Length - 1);
            ImGui.SetNextItemWidth(240);
            if (ImGui.Combo("Strategy", ref strategy, ShippingStrategyNames, ShippingStrategyNames.Length))
                Settings.ShippingStrategy.Value = strategy;

            ImGui.SameLine();
            ImGui.TextColored(Col(0.55f, 0.75f, 1f), "3.29");
            ImGui.TextColored(Col(0.65f, 0.65f, 0.65f),
                "Bars use their 3.29 values. Dust is matched 1:1 only on currency-focused shipments -- " +
                "it does not affect runegraft or tattoo rewards.");
            ImGui.Separator();

            if (strategy == 0)
            {
                RenderPrepareShipmentControls(vs);
                RenderQuotaAdvice(vs);
            }
            else
            {
                var target = Settings.TargetShipmentValue.Value;
                ImGui.Text($"Target bar value per shipment: {target:N0}");
                if (strategy == 1)
                {
                    ImGui.TextWrapped("Compare the six reward pools below. Pick the destination for the attribute/reward you want; cargo requirements are calculated independently for each possible shipment.");
                    RenderPortStrategy(vs, "DEX Runegrafts", "Riben Fell", "Sinistral, Bound, Refraction, Imbued, Agile, Suffering, Quaffing, Rotblood", target);
                    RenderPortStrategy(vs, "INT Runegrafts", "Pondium", "Connection, Resurgence, Spellbound, Novamark, Witchmark, Loyalty, Treachery, Time, Blasphemy, Warp", target);
                    RenderPortStrategy(vs, "STR Runegrafts", "Kalguur", "River, Combatant, Soulwick, Restitching, Bellows, Jeweller, Stability, Consecration, Fury, Rallying", target);
                    RenderPortStrategy(vs, "STR Tattoos", "Ngakanu", "Karui STR tattoo pool", target);
                    RenderPortStrategy(vs, "DEX Tattoos", "Te Onui", "Karui DEX tattoo pool", target);
                    RenderPortStrategy(vs, "INT Tattoos", "Moti Aro", "Karui INT tattoo pool", target);
                }
                else if (strategy == 2) RenderPortStrategy(vs, "DEX Runegrafts", "Riben Fell", "DEX pool. Bismuth: Vaal/quality skill gems; Verisium: Scarabs.", target);
                else if (strategy == 3) RenderPortStrategy(vs, "INT Runegrafts", "Pondium", "INT pool. Bismuth: flasks; Verisium: catalysts, oils, fossils, contracts and blueprints.", target);
                else if (strategy == 4) RenderPortStrategy(vs, "STR Runegrafts", "Kalguur", "STR pool. Bismuth: ward armour; Verisium: splinters. Community strategy also targets Divine Orbs here.", target);
                else if (strategy == 5) RenderPortStrategy(vs, "STR Tattoos", "Ngakanu", "STR tattoo pool. Bismuth: quality support gems; Verisium: stacked decks.", target);
                else if (strategy == 6) RenderPortStrategy(vs, "DEX Tattoos", "Te Onui", "DEX tattoo pool. Bismuth: jewels; Verisium: unique items.", target);
                else if (strategy == 7) RenderPortStrategy(vs, "INT Tattoos", "Moti Aro", "INT tattoo pool. Both Bismuth and Verisium target currency.", target);
                else
                {
                    ImGui.TextWrapped("Divine-focused method: send bars to Kalguur and match their shipment value with Theurgic Dust. Currency quantity and rarity scale with the NUMBER of ores/bars sent, not with shipment value, so the cheapest bars are loaded first -- 4m of Crimson Iron Bars is 250,000 units where 4m of Verisium Bars is only 44,444.");
                    RenderBulkAdvice(vs, "Divine shipment", "Kalguur", BarSpecs, target, includeDust: true);
                }
            }
        }
        catch (Exception ex)
        {
            ImGui.TextColored(ColRed, $"Shipping advisor error: {ex.Message}");
        }
        finally
        {
            ImGui.End();
        }
    }

    private void RenderPrepareShipmentControls(VillageScreen vs)
    {
        var shipScreen = GameController.IngameState.IngameUi.VillageShipmentScreen;
        if (shipScreen?.ShipmentConfigurationElement is not { IsVisible: true }) return;

        var availablePortCount = PortDisplayNames.Length - 1;
        if (availablePortCount <= 0) return;

        ImGui.SeparatorText("Prepare favoured shipment");
        ImGui.TextWrapped("All destinations are shown below. Each button fills that port's available favoured cargo, then matches its base shipment value with dust. It never presses Done or dispatches the ship.");
        var running = _favouredFillTask is { IsCompleted: false };
        for (var portIndex = 1; portIndex <= availablePortCount; portIndex++)
        {
            if (portIndex > 1 && (portIndex - 1) % 3 != 0) ImGui.SameLine();
            if (running) ImGui.BeginDisabled();
            if (ImGui.SmallButton($"Fill {PortDisplayNames[portIndex]}##fill_port_{portIndex}"))
            {
                _favouredFillStatus = $"Filling {PortDisplayNames[portIndex]}...";
                _favouredFillTask = FillFavouredCargoAsync(vs, portIndex);
            }
            if (running) ImGui.EndDisabled();
        }

        if (!string.IsNullOrWhiteSpace(_favouredFillStatus))
            ImGui.TextColored(_favouredFillStatus.StartsWith("Done") ? ColGreen : Col(1f, 0.8f, 0.3f), _favouredFillStatus);
    }

    private async Task FillFavouredCargoAsync(VillageScreen vs, int portIndex)
    {
        var originalMouse = Input.MousePositionNum;
        var filled = 0;
        try
        {
            if (portIndex <= 0 || portIndex >= PortDisplayNames.Length)
                throw new InvalidOperationException("Selected port has no quota data.");

            var quota = GetPortQuota(vs, portIndex);
            if (quota == null || quota.Count == 0)
                throw new InvalidOperationException(portIndex == 6
                    ? "Moti Aro quota has not been read yet. Hover the Moti Aro pylon once, then try again."
                    : "Selected port has no quota data.");

            var shipScreen = GameController.IngameState.IngameUi.VillageShipmentScreen;
            var config = shipScreen?.ShipmentConfigurationElement;
            if (config is not { IsVisible: true })
                throw new InvalidOperationException("Prepare Shipment is no longer open.");

            // Never merge an automatic plan with an existing manual shipment.
            if (ShipmentUiRowByResourceId.Keys.Any(id => ReadShipmentFieldAmount(config, id) != 0))
                throw new InvalidOperationException("The shipment form is not empty. Clear it before using Fill.");

            foreach (var request in quota.Where(x => x.Delivered < x.Requested))
            {
                var quotaRemaining = Math.Max(0, request.Requested - request.Delivered);
                var cargo = new List<(string ResourceId, int Amount)>();

                if (RefinedResourceIds.TryGetValue(request.ResourceId, out var refinedId))
                {
                    var barsAvailable = FindResourceAmountById(vs, refinedId);
                    var barsToAdd = Math.Min(barsAvailable, (int)Math.Ceiling(quotaRemaining / 5.0));
                    if (barsToAdd > 0)
                    {
                        cargo.Add((refinedId, barsToAdd));
                        quotaRemaining = Math.Max(0, quotaRemaining - barsToAdd * 5);
                    }

                    if (quotaRemaining > 0)
                    {
                        var oreAvailable = FindResourceAmountById(vs, request.ResourceId);
                        var oreToAdd = Math.Min(oreAvailable, quotaRemaining);
                        if (oreToAdd > 0) cargo.Add((request.ResourceId, oreToAdd));
                    }
                }
                else
                {
                    var available = FindResourceAmountById(vs, request.ResourceId);
                    var amount = Math.Min(available, quotaRemaining);
                    if (amount > 0) cargo.Add((request.ResourceId, amount));
                }

                foreach (var item in cargo)
                {
                    if (!await SetShipmentFieldAsync(config, item.ResourceId, item.Amount)) continue;
                    filled++;
                }
            }

            await HumanizedDelayAsync(180);
            var baseShipmentValue = ReadDisplayedShipmentValue(config);
            var dustAvailable = FindResourceAmountById(vs, "MagicDust");
            // Single monotonic action: add a small 5% buffer over the measured
            // dust-free shipment value. Never probe, reduce, or rewrite dust.
            var requestedDust = (long)Math.Ceiling(baseShipmentValue * 1.05);
            var dustToAdd = (int)Math.Min(dustAvailable, Math.Min(int.MaxValue, requestedDust));
            if (dustToAdd > 0)
            {
                await SetShipmentFieldAsync(config, "MagicDust", dustToAdd);
                await HumanizedDelayAsync(140);
            }
            var finalShipmentValue = ReadDisplayedShipmentValue(config);

            _favouredFillStatus = filled > 0
                ? $"Done for {PortDisplayNames[portIndex]}: shipment {baseShipmentValue:N0} -> {finalShipmentValue:N0} with {dustToAdd:N0} dust. Review, then press Done."
                : $"Nothing available for {PortDisplayNames[portIndex]}'s remaining quota.";
        }
        catch (Exception ex)
        {
            _favouredFillStatus = $"Fill stopped: {ex.Message}";
        }
        finally
        {
            Input.KeyUp(Keys.A);
            Input.KeyUp(Keys.V);
            Input.KeyUp(Keys.ControlKey);
            await MoveCursorHumanizedAsync(originalMouse);
        }
    }

    private async Task<bool> SetShipmentFieldAsync(Element config, string resourceId, int amount)
    {
        if (!ShipmentUiRowByResourceId.TryGetValue(resourceId, out var rowIndex)) return false;
        var input = config.GetChildAtIndex(0)?.GetChildAtIndex(2)?
            .GetChildAtIndex(rowIndex)?.GetChildAtIndex(2)?.GetChildAtIndex(0);
        if (input is not { IsVisible: true }) return false;

        SetClipboardTextSta(amount.ToString());
        var inputRect = input.GetClientRectCache;
        var target = inputRect.Center.ToVector2Num();
        if (Settings.HumanizeAutomaticInput.Value)
        {
            var jitter = 1f + Settings.HumanizerStrength.Value / 40f;
            target += new Vector2(
                (float)(Random.Shared.NextDouble() * 2 - 1) * jitter,
                (float)(Random.Shared.NextDouble() * 2 - 1) * jitter);
        }
        await MoveCursorHumanizedAsync(target);
        await HumanizedDelayAsync(80);
        Input.Click(MouseButtons.Left);
        await HumanizedDelayAsync(60);
        Input.KeyDown(Keys.ControlKey);
        Input.KeyDown(Keys.A);
        await HumanizedDelayAsync(25);
        Input.KeyUp(Keys.A);
        await HumanizedDelayAsync(20);
        Input.KeyDown(Keys.V);
        await HumanizedDelayAsync(30);
        Input.KeyUp(Keys.V);
        await HumanizedDelayAsync(20);
        Input.KeyUp(Keys.ControlKey);
        await HumanizedDelayAsync(120);
        return true;
    }

    private async Task HumanizedDelayAsync(int baseMilliseconds)
    {
        if (!Settings.HumanizeAutomaticInput.Value)
        {
            await Task.Delay(baseMilliseconds);
            return;
        }

        var strength = Settings.HumanizerStrength.Value / 100.0;
        var variance = 0.15 + 0.45 * strength;
        var factor = 1.0 + (Random.Shared.NextDouble() * 2.0 - 1.0) * variance;
        // Longer hesitations happen only between action groups, never while a
        // modifier-key sequence is in progress.
        var occasionalPause = baseMilliseconds >= 60 && Random.Shared.NextDouble() < 0.06 * strength
            ? Random.Shared.Next(90, 260)
            : 0;
        await Task.Delay(Math.Max(15, (int)(baseMilliseconds * factor) + occasionalPause));
    }

    private async Task MoveCursorHumanizedAsync(Vector2 destination)
    {
        if (!Settings.HumanizeAutomaticInput.Value)
        {
            Input.SetCursorPos(destination);
            return;
        }

        var start = Input.MousePositionNum;
        var strength = Settings.HumanizerStrength.Value / 100f;
        var steps = Random.Shared.Next(3, 6 + (int)(strength * 4));
        var bend = new Vector2(
            (float)(Random.Shared.NextDouble() * 2 - 1) * 10f * strength,
            (float)(Random.Shared.NextDouble() * 2 - 1) * 10f * strength);

        for (var step = 1; step <= steps; step++)
        {
            var t = step / (float)steps;
            // Smoothstep avoids constant-speed, perfectly linear cursor movement.
            var smoothT = t * t * (3f - 2f * t);
            var arc = bend * (4f * t * (1f - t));
            Input.SetCursorPos(Vector2.Lerp(start, destination, smoothT) + arc);
            await Task.Delay(Random.Shared.Next(7, 14 + (int)(strength * 13)));
        }
    }

    private static long ReadDisplayedShipmentValue(Element config)
    {
        var text = config.GetChildAtIndex(0)?.GetChildAtIndex(1)?
            .GetChildAtIndex(1)?.TextNoTags ?? "";
        var digits = new string(text.Where(char.IsDigit).ToArray());
        return long.TryParse(digits, out var value) ? value : 0;
    }

    private static int ReadShipmentFieldAmount(Element config, string resourceId)
    {
        if (!ShipmentUiRowByResourceId.TryGetValue(resourceId, out var rowIndex)) return 0;
        var text = config.GetChildAtIndex(0)?.GetChildAtIndex(2)?
            .GetChildAtIndex(rowIndex)?.GetChildAtIndex(2)?.GetChildAtIndex(0)?.TextNoTags ?? "";
        var digits = new string(text.Where(char.IsDigit).ToArray());
        return int.TryParse(digits, out var value) ? value : 0;
    }

    private static void SetClipboardTextSta(string text)
    {
        Exception error = null;
        var thread = new Thread(() =>
        {
            try { Clipboard.SetText(text); }
            catch (Exception ex) { error = ex; }
        });
        thread.SetApartmentState(ApartmentState.STA);
        thread.Start();
        thread.Join();
        if (error != null) throw new InvalidOperationException($"Could not set clipboard: {error.Message}");
    }

    private void RenderQuotaAdvice(VillageScreen vs, int? onlyPortIndex = null)
    {
        ImGui.TextColored(Col(0.95f, 0.82f, 0.3f), "Fill active favoured-resource quotas");
        ImGui.TextWrapped("Quotas are cumulative: partial shipments count. Send anything available now, then finish the remainder later. Bars count as 5 ore toward an ore quota. The complete ticket finishes only when every listed resource is filled.");

        var any = false;
        for (var portIndex = 1; portIndex < PortDisplayNames.Length; portIndex++)
        {
            if (onlyPortIndex.HasValue && portIndex != onlyPortIndex.Value) continue;
            var requests = GetPortQuota(vs, portIndex);
            if (requests == null) continue;
            var remaining = requests.Where(x => x.Delivered < x.Requested).ToList();
            if (remaining.Count == 0) continue;
            any = true;
            var portName = PortDisplayNames[portIndex];
            ImGui.SeparatorText(portName);
            foreach (var request in remaining)
            {
                var rawRemaining = Math.Max(0, request.Requested - request.Delivered);
                var useBars = RefinedResourceIds.TryGetValue(request.ResourceId, out var refinedId);
                var needed = useBars ? (int)Math.Ceiling(rawRemaining / 5.0) : rawRemaining;
                var cargoName = useBars ? GetResourceName(vs, refinedId) : request.Name;
                var have = FindResourceAmountById(vs, useBars ? refinedId : request.ResourceId);
                DrawCargoRow(portName, cargoName, have, Math.Min(have, needed), Math.Max(0, needed - have), 0);
            }
        }

        if (!any)
            ImGui.TextColored(ColGreen, "All visible port quotas are complete.");
    }

    private void RenderPortStrategy(VillageScreen vs, string reward, string port, string instructions, int target)
    {
        ImGui.Spacing();
        ImGui.TextWrapped($"How to: choose {port}, then load the recommended bars below. Do NOT add dust: runegrafts and tattoos are rolled on shipment value from non-dust resources only. Reward goal: {reward}. {instructions}");
        RenderBulkAdvice(vs, reward, port, BarSpecs, target, includeDust: false);
    }

    /// <summary>
    /// Recommends a cargo of bars reaching <paramref name="target"/> shipment value, optionally
    /// matched 1:1 with dust.
    ///
    /// Dust is opt-in because it only pays on one of the two reward systems. Runegrafts and
    /// tattoos roll on shipment value from non-dust resources, so dust buys nothing there;
    /// generic currency rewards do scale with it. See the wiki, and the in-game test recorded
    /// in the pull request that introduced this parameter.
    /// </summary>
    private void RenderBulkAdvice(VillageScreen vs, string title, string port, IEnumerable<BarSpec> candidates, int target, bool includeDust)
    {
        var specs = candidates.ToList();
        var rows = new List<CargoLine>();
        long accumulated = 0;

        // Cheapest bars first, which is the opposite of what a value target alone would suggest.
        // Every bar is interchangeable for the value that drives runegrafts and tattoos, so the
        // choice is free there -- and currency quantity/rarity scale with the NUMBER of ores and
        // bars sent, on a logarithmic curve, with shipment value having no effect on the odds.
        // Filling from the cheapest bar therefore carries far more units for the same value and
        // strictly dominates: 4m buys 250,000 Crimson Iron Bars against 44,444 Verisium Bars.
        foreach (var spec in specs.OrderBy(x => x.Value))
        {
            var have = FindResourceAmountById(vs, spec.ResourceId);
            var stillNeeded = Math.Max(0L, target - accumulated);
            var wanted = (int)Math.Ceiling(stillNeeded / (double)spec.Value);
            var add = Math.Min(have, wanted);
            if (add > 0 || specs.Count == 1)
                rows.Add(new CargoLine(port, spec.Name, have, add, Math.Max(0, wanted - have), (long)add * spec.Value));
            accumulated += (long)add * spec.Value;
            if (accumulated >= target) break;
        }

        var dustHave = FindResourceAmountById(vs, "MagicDust");
        var dustToAdd = (int)Math.Min(dustHave, accumulated);
        var missingBarValue = Math.Max(0L, target - accumulated);
        var missingDust = Math.Max(0L, accumulated - dustHave);

        ImGui.SeparatorText($"{title} -> {port}");
        if (ImGui.BeginTable($"ship_{title}", 6, ImGuiTableFlags.Borders | ImGuiTableFlags.RowBg | ImGuiTableFlags.SizingStretchProp))
        {
            ImGui.TableSetupColumn("Cargo");
            ImGui.TableSetupColumn("Have");
            ImGui.TableSetupColumn("Add");
            ImGui.TableSetupColumn("Missing");
            ImGui.TableSetupColumn("Value");
            ImGui.TableSetupColumn("Destination");
            ImGui.TableHeadersRow();
            foreach (var row in rows)
                DrawCargoTableRow(row);
            if (includeDust)
                DrawCargoTableRow(new CargoLine(port, "Theurgic Dust", dustHave, dustToAdd, (int)Math.Min(int.MaxValue, missingDust), dustToAdd));
            ImGui.EndTable();
        }

        if (includeDust)
        {
            var ready = accumulated >= target && dustHave >= accumulated;
            ImGui.TextColored(ready ? ColGreen : ColRed,
                ready ? $"READY: {accumulated:N0} bar value + {accumulated:N0} dust"
                      : $"Missing: {missingBarValue:N0} bar value; {Math.Max(0, accumulated - dustHave):N0} dust to match the currently selected bars");
        }
        else
        {
            ImGui.TextColored(accumulated >= target ? ColGreen : ColRed,
                accumulated >= target
                    ? $"READY: {accumulated:N0} bar value, no dust"
                    : $"Missing: {missingBarValue:N0} bar value");
        }

        // A shipment carrying only one type of ore has its currency reward capped at 500 items
        // instead of 800, so a second bar type is worth roughly 60% more currency for no extra
        // shipment value. Warn rather than splitting the plan automatically: the wiki's companion
        // note about a resource-ratio penalty is flagged as needing a retest since 3.28, so how
        // even the split has to be is not settled.
        if (rows.Count(x => x.Add > 0) < 2)
        {
            ImGui.TextColored(Col(1f, 0.8f, 0.3f),
                "Only one bar type: currency rewards cap at 500 items instead of 800. Add a second bar type.");
        }
    }

    private int FindResourceAmount(VillageScreen vs, params string[] tokens)
    {
        return vs.ZoneLoadResources.Resources
            .Where(x => tokens.Any(t => !string.IsNullOrWhiteSpace(t) &&
                ((x.Key.Export?.Name?.Contains(t, StringComparison.OrdinalIgnoreCase) ?? false) ||
                 (x.Key.Id?.Contains(t, StringComparison.OrdinalIgnoreCase) ?? false))))
            .Sum(x => x.Value);
    }

    private static int FindResourceAmountById(VillageScreen vs, string resourceId)
    {
        return vs.ZoneLoadResources.Resources
            .Where(x => string.Equals(x.Key.Id, resourceId, StringComparison.OrdinalIgnoreCase))
            .Sum(x => x.Value);
    }

    private static string GetResourceName(VillageScreen vs, string resourceId) =>
        vs.ZoneLoadResources.Resources.Keys.FirstOrDefault(x =>
            string.Equals(x.Id, resourceId, StringComparison.OrdinalIgnoreCase))?.Export?.Name ?? resourceId;

    private List<QuotaLine> GetPortQuota(VillageScreen vs, int portIndex)
    {
        if (portIndex == 6) return _motiAroQuota;
        if (portIndex <= 0 || portIndex > (vs.PortRequests?.Count ?? 0)) return null;
        return vs.PortRequests[portIndex - 1]?.Requests?
            .Where(x => x?.ResourceType != null)
            .Select(x => new QuotaLine(x.ResourceType.Id, x.ResourceType.Name,
                x.DeliveredAmount, x.RequestedAmount,
                (int)Math.Round(x.RequestMarkup *
                    (100 + vs.VillageStats.GetValueOrDefault(GameStat.VillagePortQuotaEffectivenessPct)) / 10f)))
            .ToList();
    }

    private void CaptureMotiAroQuotaFromUi()
    {
        if ((DateTime.UtcNow - _lastMotiAroScan).TotalMilliseconds < 1500) return;
        _lastMotiAroScan = DateTime.UtcNow;
        try
        {
            var shipScreen = GameController.IngameState.IngameUi.VillageShipmentScreen;
            if (shipScreen is not { IsVisible: true }) return;
            var texts = new List<string>();
            CollectVisibleText(shipScreen, texts, 0);
            // Moti Aro's title is sometimes rendered without readable TextNoTags.
            // Its 1143 km distance is stable and lets us identify the same tooltip.
            if (!texts.Any(x => x.Contains("Moti Aro", StringComparison.OrdinalIgnoreCase) ||
                                (x.Contains("Distance", StringComparison.OrdinalIgnoreCase) &&
                                 new string(x.Where(char.IsDigit).ToArray()).Contains("1143")))) return;
            var parsed = ParseMotiAroQuota(texts);
            if (parsed.Count > 0) _motiAroQuota = parsed;
        }
        catch { /* UI changes while the cursor moves; retry on the next scan. */ }
    }

    private static void CollectVisibleText(Element element, List<string> output, int depth)
    {
        if (element == null || depth > 14 || !element.IsVisible) return;
        var text = element.TextNoTags;
        if (!string.IsNullOrWhiteSpace(text))
            output.AddRange(text.Split(['\r', '\n'], StringSplitOptions.RemoveEmptyEntries)
                .Select(x => x.Trim()).Where(x => x.Length > 0));
        foreach (var child in element.Children) CollectVisibleText(child, output, depth + 1);
    }

    private static List<QuotaLine> ParseMotiAroQuota(List<string> texts)
    {
        var aliases = new (string Label, string Id)[]
        {
            ("Crimson Iron", "IronOre"), ("Orichalcum", "CopperOre"), ("Petrified Amber", "Amber"),
            ("Bismuth", "BismuthOre"), ("Verisium", "VerisiumOre"), ("Wheat", "Wheat"),
            ("Corn", "Corn"), ("Pumpkin", "Pumpkin"), ("Orgourd", "Globulora"),
            ("Blue Zanthimum", "Orbisfera")
        };
        var result = new List<QuotaLine>();
        for (var i = 0; i < texts.Count; i++)
        {
            var alias = aliases.FirstOrDefault(x => texts[i].Contains(x.Label, StringComparison.OrdinalIgnoreCase));
            if (alias.Id == null) continue;
            var joined = string.Join(" ", texts.Skip(i).Take(7));
            var ratio = Regex.Match(joined, @"(?<done>[\d\s,]*)\s*/\s*(?<total>[\d\s,]+)");
            if (!ratio.Success) continue;
            static int Number(string s) => int.TryParse(new string(s.Where(char.IsDigit).ToArray()), out var n) ? n : 0;
            var total = Number(ratio.Groups["total"].Value);
            if (total <= 0) continue;
            var bonusMatch = Regex.Match(joined, @"\+(?<bonus>\d+)\s*%");
            result.Add(new QuotaLine(alias.Id, alias.Label, Number(ratio.Groups["done"].Value), total,
                bonusMatch.Success ? Number(bonusMatch.Groups["bonus"].Value) : 0));
            i += 1;
        }
        return result.GroupBy(x => x.ResourceId).Select(x => x.First()).ToList();
    }

    private static void DrawCargoRow(string port, string cargo, int have, int add, int missing, long value)
    {
        ImGui.TextColored(missing == 0 ? ColGreen : ColRed,
            $"{port}: {cargo} - have {have:N0}, add {add:N0}, missing {missing:N0}" +
            (value > 0 ? $", value {value:N0}" : ""));
    }

    private static void DrawCargoTableRow(CargoLine row)
    {
        ImGui.TableNextRow();
        ImGui.TableNextColumn(); ImGui.Text(row.Cargo);
        ImGui.TableNextColumn(); ImGui.Text($"{row.Have:N0}");
        ImGui.TableNextColumn(); ImGui.TextColored(row.Add > 0 ? ColGreen : Col(0.6f, 0.6f, 0.6f), $"{row.Add:N0}");
        ImGui.TableNextColumn(); ImGui.TextColored(row.Missing == 0 ? ColGreen : ColRed, $"{row.Missing:N0}");
        ImGui.TableNextColumn(); ImGui.Text($"{row.Value:N0}");
        ImGui.TableNextColumn(); ImGui.Text(row.Port);
    }

    private void RenderPortQuotaStatusWindow(VillageScreen vs)
    {
        if (!Settings.ShowHarbourAdvisor || vs?.PortRequests == null) return;
        if (GameController.IngameState.IngameUi.VillageShipmentScreen is not { IsVisible: true }) return;

        ImGui.SetNextWindowSize(new Vector2(430, 0), ImGuiCond.FirstUseEver);
        ImGui.SetNextWindowPos(new Vector2(Math.Max(20, ImGui.GetIO().DisplaySize.X - 450), 90), ImGuiCond.FirstUseEver);
        var open = ImGui.Begin("Port Quota Status", ImGuiWindowFlags.AlwaysAutoResize);
        try
        {
            if (!open) return;
            ImGui.TextColored(Col(0.65f, 0.75f, 1f), "Favoured quotas - live Harbour status");
            ImGui.TextColored(Col(0.65f, 0.65f, 0.65f), "Partial shipments count. Expand a port for cargo details.");

            for (var portIndex = 1; portIndex < PortDisplayNames.Length; portIndex++)
            {
                var requests = GetPortQuota(vs, portIndex);
                if (requests == null || requests.Count == 0)
                {
                    if (portIndex == 6) ImGui.TextColored(Col(1f, 0.8f, 0.2f), "Moti Aro: hover its pylon once to read the quota");
                    continue;
                }
                var completeCount = requests.Count(x => x.Delivered >= x.Requested);
                var canFinishAll = true;
                var canSendAnything = false;

                foreach (var request in requests.Where(x => x.Delivered < x.Requested))
                {
                    var remaining = Math.Max(0, request.Requested - request.Delivered);
                    var useBars = RefinedResourceIds.TryGetValue(request.ResourceId, out var refinedId);
                    var needed = useBars ? (int)Math.Ceiling(remaining / 5.0) : remaining;
                    var have = FindResourceAmountById(vs, useBars ? refinedId : request.ResourceId);
                    canFinishAll &= have >= needed;
                    canSendAnything |= have > 0;
                }

                var complete = completeCount == requests.Count;
                var status = complete ? "COMPLETE"
                    : canFinishAll ? "TICKET READY"
                    : canSendAnything ? "PARTIAL NOW"
                    : "WAITING";
                var color = complete || canFinishAll ? ColGreen
                    : canSendAnything ? Col(1f, 0.8f, 0.2f)
                    : ColRed;

                ImGui.PushStyleColor(ImGuiCol.Text, color);
                var expanded = ImGui.TreeNode($"{PortDisplayNames[portIndex]}: {completeCount}/{requests.Count} [{status}]##quota_{portIndex}");
                ImGui.PopStyleColor();
                if (!expanded) continue;

                foreach (var request in requests)
                {
                    var remaining = Math.Max(0, request.Requested - request.Delivered);
                    var useBars = RefinedResourceIds.TryGetValue(request.ResourceId, out var refinedId);
                    var needed = useBars ? (int)Math.Ceiling(remaining / 5.0) : remaining;
                    var cargoName = useBars ? GetResourceName(vs, refinedId) : request.Name;
                    var have = remaining == 0 ? 0 : FindResourceAmountById(vs, useBars ? refinedId : request.ResourceId);
                    var missing = Math.Max(0, needed - have);
                    ImGui.TextColored(remaining == 0 || missing == 0 ? ColGreen : ColRed,
                        $"{cargoName}: {request.Delivered:N0}/{request.Requested:N0} | have {have:N0}, missing {missing:N0}");
                }
                ImGui.TreePop();
            }
        }
        finally
        {
            ImGui.End();
        }
    }

    private void RenderShipmentScreen(VillageScreen vs)
    {
        if (vs == null) return;
        if (GameController.IngameState.IngameUi.VillageShipmentScreen is not
            { IsVisible: true } shipScreen) return;

        var portRequests = vs.PortRequests;
        if (shipScreen.ShipIsOpened)
        {
            var idx = shipScreen.OpenedShipIndex;
            if (idx >= 0 && idx < vs.ShipInfo.Count)
            {
                var targetPort = vs.ShipInfo[idx].TargetPort;
                var portIdx    = GameController.Files.VillageShippingPorts.EntriesList.IndexOf(targetPort);
                var placement  = shipScreen.ShipmentConfigurationElement
                    .GetClientRectCache.TopRight.ToVector2Num();

                if (portIdx > 0 && portIdx <= portRequests.Count)
                    DrawPortRequests(targetPort.Id, portRequests[portIdx - 1].Requests, vs, placement);
                else if (portIdx == 0)
                    Graphics.DrawTextWithBackground("No port selected...", placement, Color.Black);
            }
        }

        foreach (var (portIdx, portEl) in shipScreen.PortElementsByIndex)
        {
            if (portIdx > 0 && portIdx <= portRequests.Count)
                DrawPortRequests(GameController.Files.VillageShippingPorts.EntriesList[portIdx].Id,
                    portRequests[portIdx - 1].Requests, vs,
                    portEl.GetClientRectCache.TopRight.ToVector2Num());
        }

        // Current 3.29 UI can leave PortElementsByIndex empty while a pylon details
        // card is open. Detect its visible title and anchor the quota status there.
        if (shipScreen.PortElementsByIndex.Count == 0)
        {
            for (var portIdx = 1; portIdx < PortDisplayNames.Length && portIdx <= portRequests.Count; portIdx++)
            {
                var title = shipScreen.FindChildRecursive(PortDisplayNames[portIdx], false, 12);
                if (title is not { IsVisible: true }) continue;
                var placement = title.GetClientRectCache.BottomRight.ToVector2Num() + new Vector2(12, 8);
                DrawPortRequests(PortDisplayNames[portIdx], portRequests[portIdx - 1].Requests, vs, placement);
                break;
            }
        }
    }

    private void DrawPortRequests(string portName, List<VillageShipmentRequest> requests, VillageScreen vs,
        Vector2 placement)
    {
        if (requests == null || requests.Count == 0) return;
        var offset = Vector2.Zero;
        var incomplete = requests.Where(x => x.DeliveredAmount < x.RequestedAmount).ToList();
        var allReady = incomplete.Count > 0;
        var anythingNow = false;

        var header = incomplete.Count == 0
            ? $"{portName}: QUOTA COMPLETE"
            : $"{portName}: {requests.Count - incomplete.Count}/{requests.Count} quota lines complete";
        var headerColor = incomplete.Count == 0 ? Settings.GoodColor : Settings.NeutralColor;
        var headerSize = Graphics.DrawTextWithBackground(header, placement + offset, headerColor, Color.Black);
        offset.Y += headerSize.Y;

        foreach (var r in requests)
        {
            var eff    = 100 + r.RequestMarkup *
                (100 + vs.VillageStats.GetValueOrDefault(GameStat.VillagePortQuotaEffectivenessPct)) / 10;
            var complete = r.DeliveredAmount >= r.RequestedAmount;
            var useBars = r.ResourceType.UpgradedExport != null;
            var rawRemaining = Math.Max(0, r.RequestedAmount - r.DeliveredAmount);
            var needed = useBars ? (int)Math.Ceiling(rawRemaining / 5.0) : rawRemaining;
            var cargoName = useBars ? r.ResourceType.UpgradedExport.Name : r.ResourceType.Name;
            var have = complete ? 0 : useBars
                ? FindResourceAmount(vs, cargoName)
                : FindResourceAmount(vs, cargoName, r.ResourceType.Id);
            var canFinish = complete || have >= needed;
            anythingNow |= !complete && have > 0;
            allReady &= canFinish;

            var status = complete ? "DONE"
                : canFinish ? "READY"
                : have > 0 ? "PARTIAL NOW"
                : "WAITING";
            var missing = Math.Max(0, needed - have);
            var txt = complete
                ? $"  {r.ResourceType.Name}: {r.DeliveredAmount:N0}/{r.RequestedAmount:N0} [{status}]"
                : $"  {cargoName}: {r.DeliveredAmount:N0}/{r.RequestedAmount:N0} | have {have:N0}, send {Math.Min(have, needed):N0}, missing {missing:N0} | +{eff - 100:F0}% [{status}]";
            var color = complete || canFinish ? Settings.GoodColor
                : have > 0 ? new Color(255, 205, 60)
                : Settings.BadColor;
            var sz = Graphics.DrawTextWithBackground(txt, placement + offset, color, Color.Black);
            offset.Y += sz.Y;
        }

        if (incomplete.Count > 0)
        {
            var summary = allReady
                ? "TICKET READY - all remaining lines can be completed"
                : anythingNow
                    ? "PARTIAL SHIPMENT AVAILABLE - progress is cumulative"
                    : "NO REQUESTED CARGO AVAILABLE YET";
            var summaryColor = allReady ? Settings.GoodColor
                : anythingNow ? new Color(255, 205, 60)
                : Settings.BadColor;
            Graphics.DrawTextWithBackground(summary, placement + offset, summaryColor, Color.Black);
        }
    }

    // ─────────────────────────────────────────────────────────────────────────
    // Color helpers
    // ─────────────────────────────────────────────────────────────────────────

    private static Vector4 Col(float r, float g, float b, float a = 1f) => new(r, g, b, a);

    private static readonly Vector4 ColGreen = new(0.2f, 1f, 0.2f, 1f);
    private static readonly Vector4 ColRed   = new(1f, 0.25f, 0.25f, 1f);

    // Efficiency color relative to market average (rel = actual / average)
    private static Vector4 EffCol(float rel) => rel switch
    {
        >= 1.10f => new Vector4(0.2f, 1f,   0.2f, 1f),   // >+10% vs avg: green
        >= 0.90f => new Vector4(1f,   0.9f, 0.2f, 1f),   // ±10%: yellow
        _        => new Vector4(1f,   0.3f, 0.3f, 1f),   // <-10%: red
    };
}

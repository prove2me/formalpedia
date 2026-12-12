-- Prove2me | Theorems.hex_c1.hex_39.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_09
-- name    : AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_09
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-12T00:00:53.038811+00:00
-- url     : https://prove2.me/theorems/c1390fb0-f8b1-5540-8384-d45bb437852e
-- title:
--   Output matching through sampled RAM termination
-- statement:
--   An aligned sampled RAM run reaches termination and matches the reference snapshots under the per-repair sample bound, satisfying the resource guarantees.

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout
open MeasureTheory Filter Set VehicleRoutingSurvey.Routing
open scoped Classical BigOperators ENNReal Topology

theorem AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_09 : ∀ (e : AdaptiveRefresh.Main.RAMImplementation.CoupledInput),
  e.Valid →
    e.η ≤ 1 / 2 →
      ∀ (c : ℝ),
        e.SamplerBound (AdaptiveRefresh.Main.RAMImplementation.CoupledInput.sampleLimit e.K e.m e.η e.Δ c) →
          (e.actual e.horizon).stopped = Bool.true →
            (∀ (i : ℕ), (e.actual i).refreshes ≤ 2 * (e.actual i).deletions + 3) →
              AdaptiveRefresh.Main.RAMImplementation.SampledExecutionMatches e.K e.n e.m e.T e.η e.G e.S e.strategy
                (AdaptiveRefresh.Main.RAMImplementation.sampledTransferBounds e.K c) e.ram e.raw := by sorry

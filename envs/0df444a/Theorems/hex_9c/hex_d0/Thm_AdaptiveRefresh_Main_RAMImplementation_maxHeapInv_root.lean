-- Prove2me | Theorems.hex_9c.hex_d0.Thm_AdaptiveRefresh_Main_RAMImplementation_maxHeapInv_root
-- name    : AdaptiveRefresh.Main.RAMImplementation.maxHeapInv_root
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T22:46:06.513434+00:00
-- url     : https://prove2.me/theorems/9cd00a49-723d-5f9a-9f9e-d976032f57b1
-- title:
--   The heap root gives the first vertex of maximum score
-- statement:
--   The root of a valid heap stores the maximum score and the least valid vertex attaining it.

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout
open MeasureTheory Filter Set VehicleRoutingSurvey.Routing
open scoped Classical BigOperators ENNReal Topology

theorem AdaptiveRefresh.Main.RAMImplementation.maxHeapInv_root : ∀ {n d base : ℕ} {score : Fin n → ℝ} {nm : ℕ → ℕ} {rm : ℕ → ℝ},
  0 < n →
    n ≤ 2 ^ d →
      (∀ (v : Fin n), 0 ≤ score v) →
        AdaptiveRefresh.Main.RAMImplementation.MaxHeapInv n (2 ^ d) base score nm rm →
          ∃ u,
            rm (base + 1) = score u ∧
              nm (base + 1) = ↑u ∧ (∀ (v : Fin n), score v ≤ score u) ∧ ∀ (v : Fin n), score v = score u → u ≤ v := by sorry

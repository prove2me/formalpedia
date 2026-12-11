-- Prove2me | Theorems.hex_6a.hex_32.Thm_AdaptiveRefresh_Main_RAMImplementation_counterPathKernel_restores_heap
-- name    : AdaptiveRefresh.Main.RAMImplementation.counterPathKernel_restores_heap
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T22:38:02.003453+00:00
-- url     : https://prove2.me/theorems/6a32294f-03e2-572c-8ce5-cadad398b6d1
-- title:
--   The counter path kernel restores heap summaries
-- statement:
--   After a leaf changes, the RAM restores the values and winning vertex indices along the affected ancestor path within the stated work bound.

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout
open MeasureTheory Filter Set VehicleRoutingSurvey.Routing
open scoped Classical BigOperators ENNReal Topology

theorem AdaptiveRefresh.Main.RAMImplementation.counterPathKernel_restores_heap : ∀ (s : VehicleRoutingSurvey.Routing.ArithmeticState) (links base node limit : ℕ) (value : ℕ → ℝ) (winner : ℕ → ℕ),
  s.pc = 0 →
    s.halted = Bool.false →
      s.nr 84 = links →
        s.nr 86 = base →
          s.nr 85 = node →
            (∀ j ∈ AdaptiveRefresh.Main.RAMImplementation.heapUpdatePath node, s.nm (links + j) = j / 2) →
              (∀ x ∈ AdaptiveRefresh.Main.RAMImplementation.heapUpdatePath node,
                  ∀ y ∈ AdaptiveRefresh.Main.RAMImplementation.heapUpdatePath node, links + x ≠ base + y) →
                (∀ j < limit,
                    j ∉ AdaptiveRefresh.Main.RAMImplementation.heapUpdatePath node →
                      s.rm (base + j) = value j ∧ s.nm (base + j) = winner j) →
                  (∀ j ∈ AdaptiveRefresh.Main.RAMImplementation.heapUpdatePath node,
                      2 * j + 1 < limit ∧
                        value j = Max.max (value (2 * j)) (value (2 * j + 1)) ∧
                          winner j = if value (2 * j + 1) ≤ value (2 * j) then winner (2 * j) else winner (2 * j + 1)) →
                    have cost := 15 * (AdaptiveRefresh.Main.RAMImplementation.heapUpdatePath node).length + 3;
                    have a :=
                      (VehicleRoutingSurvey.Routing.arithmeticStep
                            AdaptiveRefresh.Main.RAMImplementation.counterPathKernel)^[cost]
                        s;
                    cost ≤ 15 * (node.log2 + 1) + 3 ∧
                      a.pc = 21 ∧
                        a.halted = Bool.false ∧ ∀ j < limit, a.rm (base + j) = value j ∧ a.nm (base + j) = winner j := by sorry

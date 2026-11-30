-- Prove2me | Theorems.hex_a3.hex_32.Thm_Kyprianou_Ch05_interiorStripRectangleWeakLimitV1
-- name    : Kyprianou.Ch05.interiorStripRectangleWeakLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:37:12.103527+00:00
-- url     : https://prove2.me/theorems/a3322abb-8681-489b-91f8-e2c0cb73679d
-- title:
--   Interior rectangle limits determine probability weak convergence in the passage strip
-- statement:
--   Interior rectangle limits determine probability weak convergence in the passage strip
-- source:
--   Kyprianou (2006), Theorem 5.16

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.interiorStripRectangleWeakLimitV1 {I : Type} (l : Filter I) [l.IsCountablyGenerated]
    (M : I → ProbabilityMeasure (Real × Real)) (R : ProbabilityMeasure (Real × Real))
    (hfull : (R : Measure (Real × Real)) (Ioi (0 : Real) ×ˢ Ioo (0 : Real) 1)ᶜ = 0)
    (hlim : ∀ a A b B : Real, 0 < a → a < A → 0 < b → b < B → B < 1 →
      Tendsto (fun i => M i (Ioc a A ×ˢ Ico b B)) l
        (nhds (R (Ioc a A ×ˢ Ico b B)))) :
    Tendsto M l (nhds R) := by sorry

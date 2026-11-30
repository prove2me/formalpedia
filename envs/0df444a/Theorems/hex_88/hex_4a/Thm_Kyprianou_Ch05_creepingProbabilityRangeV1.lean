-- Prove2me | Theorems.hex_88.hex_4a.Thm_Kyprianou_Ch05_creepingProbabilityRangeV1
-- name    : Kyprianou.Ch05.creepingProbabilityRangeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:11:25.743968+00:00
-- url     : https://prove2.me/theorems/884a6d79-6684-56f5-88ad-14554b6ad227
-- title:
--   creepingProbabilityRangeV1
-- statement:
--   A probability of any event has extended mass at most one, and its finite real conversion belongs to the unit interval.
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.creepingProbabilityRangeV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal) (x : ℝ) :
    0 ≤ creepingProbability P Y death x ∧ creepingProbability P Y death x ≤ 1 := by sorry

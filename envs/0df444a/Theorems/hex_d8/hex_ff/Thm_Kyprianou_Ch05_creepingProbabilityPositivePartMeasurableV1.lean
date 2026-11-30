-- Prove2me | Theorems.hex_d8.hex_ff.Thm_Kyprianou_Ch05_creepingProbabilityPositivePartMeasurableV1
-- name    : Kyprianou.Ch05.creepingProbabilityPositivePartMeasurableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:34:26.454075+00:00
-- url     : https://prove2.me/theorems/d8ff9393-7b3a-5a3c-ad98-5ca17c70c86e
-- title:
--   creepingProbabilityPositivePartMeasurableV1
-- statement:
--   Use the accepted joint measurable clock and universal right evaluation in the discounted stopped-value formula. Tonelli measurability gives the positive-part creeping probability.
-- source:
--   Kyprianou (2006), Chapter 5, Theorem 5.9

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.creepingProbabilityPositivePartMeasurableV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta : ℝ) (hKilled : IsKilledSubordinator P Y death eta) :
    Measurable (fun x : ℝ => if 0 < x then creepingProbability P Y death x else 0) := by sorry

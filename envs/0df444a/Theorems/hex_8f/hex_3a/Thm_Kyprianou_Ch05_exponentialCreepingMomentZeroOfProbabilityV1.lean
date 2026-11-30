-- Prove2me | Theorems.hex_8f.hex_3a.Thm_Kyprianou_Ch05_exponentialCreepingMomentZeroOfProbabilityV1
-- name    : Kyprianou.Ch05.exponentialCreepingMomentZeroOfProbabilityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T22:40:06.165803+00:00
-- url     : https://prove2.me/theorems/8f3ab8f6-fac6-5c60-b78e-9461488cefd0
-- title:
--   Zero creeping probability forces zero discounted creeping moment
-- statement:
--   A zero ordinary creeping probability implies the corresponding event is null under a probability measure. The exponentially weighted integrand is zero almost everywhere, for every real discount parameter.
-- source:
--   Kyprianou (2006), Exercise 5.5(iv), null-event reduction

import Mathlib
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem Kyprianou.Ch05.exponentialCreepingMomentZeroOfProbabilityV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (alpha x : ℝ) (h : creepingProbability P Y death x = 0) :
    exponentialCreepingMoment P Y death alpha x = 0 := by sorry

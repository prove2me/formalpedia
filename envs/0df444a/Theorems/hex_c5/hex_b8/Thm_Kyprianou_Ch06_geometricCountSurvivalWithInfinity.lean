-- Prove2me | Theorems.hex_c5.hex_b8.Thm_Kyprianou_Ch06_geometricCountSurvivalWithInfinity
-- name    : Kyprianou.Ch06.geometricCountSurvivalWithInfinity
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T23:15:39.25264+00:00
-- url     : https://prove2.me/theorems/c5b82bd7-b214-5108-ab13-bfe7b9f2b042
-- title:
--   Geometric count survival including infinite count
-- statement:
--   The upper tail is one at zero. For n+1 the n-th tail is the disjoint union of the n-th atom and the next tail, even when the count may be infinite. The specified atom probability and rho^n = rho^(n+1) + (1-rho)rho^n give the result by cancellation of the finite atom. This includes rho=1 and the infinite-count boundary without needing a separate infinite-count assumption.
-- source:
--   Kyprianou (2006), Exercise 6.3

import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Data.ENNReal.Real
open MeasureTheory
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem geometricCountSurvivalWithInfinity {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Z : Omega → WithTop Nat) (hZ : Measurable Z)
    (rho : Real) (hrho : 0 < rho ∧ rho ≤ 1)
    (hpmf : ∀ n : Nat, P {w | Z w = (n : WithTop Nat)} =
        ENNReal.ofReal ((1-rho) * rho ^ n)) (n : Nat) :
    P {w | (n : WithTop Nat) ≤ Z w} = ENNReal.ofReal (rho ^ n) := by
  sorry
end Kyprianou.Ch06

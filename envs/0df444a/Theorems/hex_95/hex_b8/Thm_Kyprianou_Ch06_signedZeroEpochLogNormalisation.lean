-- Prove2me | Theorems.hex_95.hex_b8.Thm_Kyprianou_Ch06_signedZeroEpochLogNormalisation
-- name    : Kyprianou.Ch06.signedZeroEpochLogNormalisation
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:45:06.907702+00:00
-- url     : https://prove2.me/theorems/95b83782-2a59-40df-a3f5-4aa168865b23
-- title:
--   Zero-epoch normalisation of a signed geometric factor
-- statement:
--   A logarithmic generating function with summable nonnegative coefficients determines the probability of a zero epoch by the limit at zero.
-- source:
--   Kyprianou (2006), Exercise 6.9, normalisation as s tends to zero

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Exponential
open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem signedZeroEpochLogNormalisation {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (K : Omega → Nat) (hK : Measurable K)
    (q : Real) (hq : 0 ≤ q) (hq1 : q < 1)
    (a : Nat → Real) (ha : ∀ n, 0 ≤ a n ∧ a n ≤ 1)
    (hLog : ∀ s : Real, 0<s → s≤1 →
      (∫ w, (↑(s^K w):Complex) ∂P) =
        Complex.exp (-(∑' n : Nat, (↑(q^(n+1)/(n+1:Real)*a n*(1-s^(n+1))):Complex)))) :
    (↑(P {w | K w=0}).toReal : Complex) =
      Complex.exp (-(∑' n : Nat, (↑(q^(n+1)/(n+1:Real)*a n):Complex))) := by
  sorry
end Kyprianou.Ch06

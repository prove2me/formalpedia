-- Prove2me | Theorems.hex_d2.hex_9f.Thm_Kyprianou_Ch06_weightedSupremumTailKernel
-- name    : Kyprianou.Ch06.weightedSupremumTailKernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T08:28:54.640949+00:00
-- url     : https://prove2.me/theorems/d29fe22a-3545-5e5e-a58e-5611c41c1597
-- title:
--   Weighted supremum tail kernel including the diagonal
-- statement:
--   Evaluate the barrier integral of an exponentially weighted nonnegative probability law for all nonnegative beta and positive q, including q=beta.
-- source:
--   Kyprianou (2006), Theorem 6.17(ii), integrated overshoot; Fubini and elementary exponential primitive.

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Exp
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem weightedSupremumTailKernel
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (beta q : ℝ)
    (hb : 0 ≤ beta) (hq : 0 < q) (hs : Q (Iio 0) = 0) :
    (∫ x in Ioi (0 : ℝ), Real.exp ((beta-q)*x) *
      (∫ z in Ioi x, Real.exp (-beta*z) ∂Q)) =
      if q = beta then ∫ z, z * Real.exp (-beta*z) ∂Q
      else ((∫ z, Real.exp (-beta*z) ∂Q) -
        (∫ z, Real.exp (-q*z) ∂Q)) / (q-beta) := by
  sorry
end Kyprianou.Ch06

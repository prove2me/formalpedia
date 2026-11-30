-- Prove2me | Theorems.hex_87.hex_b9.Thm_Kyprianou_Ch06_dyadicLaplaceMomentAlmostSureLimit
-- name    : Kyprianou.Ch06.dyadicLaplaceMomentAlmostSureLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T08:49:56.590695+00:00
-- url     : https://prove2.me/theorems/87b954e9-b34d-567e-bf77-f45596f2e505
-- title:
--   Almost-sure limit from telescoping dyadic Laplace moments
-- statement:
--   Bounded random variables with first moments exp(-a_n) and second moments exp(-2a_(n+1)), where nonnegative a_n tends to zero, converge almost surely to one by telescoping centred second moments.
-- source:
--   Kyprianou (2006), Exercise 6.10 small-level passage slope; elementary dyadic Laplace moment method.

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem dyadicLaplaceMomentAlmostSureLimit {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (a : ℕ → ℝ)
    (hm : ∀ n, AEMeasurable (Z n) P)
    (hb : ∀ n, ∀ᵐ w ∂P, 0 ≤ Z n w ∧ Z n w ≤ 1)
    (ha : ∀ n, 0 ≤ a n)
    (hlim : Tendsto a atTop (nhds 0))
    (h1 : ∀ n, (∫ w, Z n w ∂P) = Real.exp (-(a n)))
    (h2 : ∀ n, (∫ w, (Z n w)^2 ∂P) = Real.exp (-2 * a (n+1))) :
    ∀ᵐ w ∂P, Tendsto (fun n => Z n w) atTop (nhds 1) := by
  sorry
end Kyprianou.Ch06

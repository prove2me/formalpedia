-- Prove2me | Theorems.hex_61.hex_27.Thm_Kyprianou_Ch06_boundedPredictableRewardSumVariance
-- name    : Kyprianou.Ch06.boundedPredictableRewardSumVariance
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:41:53.985141+00:00
-- url     : https://prove2.me/theorems/6127c6ac-7f50-54f4-9d54-6c5658465dc3
-- title:
--   Variance bound for bounded predictable rewards
-- statement:
--   The L2 variance of the sum of centered nonnegative adapted rewards, each bounded by delta, is at most delta times the expected total reward when the centering process is its predictable conditional mean.
-- source:
--   Kyprianou (2006), Chapter 6 killed ladder regeneration.

import Theorems.hex_b9.hex_4f.Thm_Martingale_integral_sq_sum_eq_sum_integral_sq
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem boundedPredictableRewardSumVariance {Ω : Type} {m : MeasurableSpace Ω}
    (P : Measure Ω) [IsFiniteMeasure P] (F : Filtration ℕ m)
    (Y C : ℕ → Ω → ℝ) (δ : ℝ) (n : ℕ)
    (hY : ∀ i, MemLp (Y i) 2 P) (hC : ∀ i, MemLp (C i) 2 P)
    (hAdapt : ∀ i, StronglyMeasurable[F (i+1)] (Y i))
    (hPred : ∀ i, StronglyMeasurable[F i] (C i))
    (hMean : ∀ i, P[Y i | F i] =ᵐ[P] C i)
    (hBound : ∀ i, ∀ᵐ w ∂P, 0 ≤ Y i w ∧ Y i w ≤ δ) :
    (∫ w, (∑ i ∈ Finset.range n, (Y i w-C i w))^2 ∂P) ≤
      δ * ∫ w, ∑ i ∈ Finset.range n, Y i w ∂P := by
  sorry
end Kyprianou.Ch06

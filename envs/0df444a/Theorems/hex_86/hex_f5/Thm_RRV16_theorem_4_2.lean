-- Prove2me | Theorems.hex_86.hex_f5.Thm_RRV16_theorem_4_2
-- name    : RRV16.theorem_4_2
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-08T18:26:22.996486+00:00
-- url     : https://prove2.me/theorems/86f531f3-3ecf-50a3-8294-3f6f18138ba5
-- title:
--   Theorem 4.2 — Concentration on a range of scales
-- statement:
--   Under the same exponential-moment condition, let $c>0$ and $s,t\ge1$. The event $|A|\ge sB$ and $c\le B\le tc$ has probability at most $2\sqrt e(1+2s\log t)e^{-s^2/2}$.
-- source:
--   Rogers, Roth, Ullman and Vadhan, arXiv:1605.08294v3, §4, Theorem 4.2. https://arxiv.org/pdf/1605.08294

import Mathlib

open MeasureTheory

namespace RRV16

/-- Theorem 4.2. Restricting the normalizer to a fixed interval gives a two-sided
tail bound whose dependence on the ratio of the endpoints is logarithmic. -/
theorem theorem_4_2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A B : Ω → ℝ) (hA : Measurable A) (hB : Measurable B)
    (hBpos : ∀ᵐ ω ∂μ, 0 < B ω)
    (hint : ∀ u : ℝ, Integrable (fun ω => Real.exp (u * A ω - u ^ 2 / 2 * B ω ^ 2)) μ)
    (hcanonical : ∀ u : ℝ,
      (∫ ω, Real.exp (u * A ω - u ^ 2 / 2 * B ω ^ 2) ∂μ) ≤ 1)
    (c s t : ℝ) (hc : 0 < c) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    μ.real {ω | s * B ω ≤ |A ω| ∧ c ≤ B ω ∧ B ω ≤ t * c} ≤
      2 * Real.sqrt (Real.exp 1) * (1 + 2 * s * Real.log t) * Real.exp (-(s ^ 2) / 2) := by sorry

end RRV16

-- Prove2me | Theorems.hex_73.hex_c9.Thm_RRV16_theorem_4_1
-- name    : RRV16.theorem_4_1
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-08T18:25:41.176353+00:00
-- url     : https://prove2.me/theorems/73c9d86b-1abb-5205-8032-125de33d6dca
-- title:
--   Theorem 4.1 — Concentration at a fixed scale
-- statement:
--   Suppose $B>0$ almost surely and $\mathbb E[\exp(uA-u^2 B^2/2)]\le1$ for every real $u$. For $0<\delta\le1/e$ and a fixed $\beta>0$, the probability that $|A|$ reaches $\sqrt{(B^2+\beta)(2+\log(1+B^2/\beta))\log(1/\delta)}$ is at most $\delta$.
-- source:
--   Rogers, Roth, Ullman and Vadhan, arXiv:1605.08294v3, §4, Theorem 4.1, Equation (2). https://arxiv.org/pdf/1605.08294

import Mathlib

open MeasureTheory

namespace RRV16

/-- Theorem 4.1. The canonical exponential moment condition bounds the two-sided tail
of a self-normalized random variable at any fixed regularization scale. -/
theorem theorem_4_1 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A B : Ω → ℝ) (hA : Measurable A) (hB : Measurable B)
    (hBpos : ∀ᵐ ω ∂μ, 0 < B ω)
    (hint : ∀ u : ℝ, Integrable (fun ω => Real.exp (u * A ω - u ^ 2 / 2 * B ω ^ 2)) μ)
    (hcanonical : ∀ u : ℝ,
      (∫ ω, Real.exp (u * A ω - u ^ 2 / 2 * B ω ^ 2) ∂μ) ≤ 1)
    (δ β : ℝ) (hδ : 0 < δ) (hδmax : δ ≤ 1 / Real.exp 1) (hβ : 0 < β) :
    μ.real {ω | Real.sqrt ((B ω ^ 2 + β) * (2 + Real.log (B ω ^ 2 / β + 1)) *
      Real.log (1 / δ)) ≤ |A ω|} ≤ δ := by sorry

end RRV16

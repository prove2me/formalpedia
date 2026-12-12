-- Prove2me | Theorems.hex_c3.hex_3f.Thm_VSPSqrt_lemma_4_1
-- name    : VSPSqrt.lemma_4_1
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T19:40:21.390432+00:00
-- url     : https://prove2.me/theorems/c33fa16b-7c5a-5ae7-ab6e-76245846e63d
-- title:
--   Lemma 4.1 — a vanishing even moment bounds the center
-- statement:
--   Fix an integer $k\ge1$ and $\tau\ge0$. On a probability space, let $\mathcal F$ be a sub-$\sigma$-field, let $Q$ be a complex random variable, and let $\alpha$ be a real $\mathcal F$-measurable random variable. Assume $Q,\alpha\in L^{2k}$ and $\mathbb EQ^{2k}=0$. Suppose that
--   $$\kappa_l:=\mathbb E\bigl[(Q-\alpha)^l\mid\mathcal F\bigr],\qquad \|\kappa_l\|_{2k/l}\le(l\tau)^l\qquad(1\le l\le2k).$$
--   Then
--   $$\|\alpha\|_{2k}\le4ek\tau,\qquad \bigl\|\mathbb E[Q^k\mid\mathcal F]\bigr\|_2\le(12k\tau)^k .$$
--
--   The absolute value is taken after the conditional expectation. This is the abstract step behind Theorem 3.1: the vanishing even moment forces the center to be small.
-- source:
--   C. Wang, "Tight Bounds on the Randomized Communication Complexity of Vector-in-Subspace", arXiv:2610.30052 (2026), https://arxiv.org/abs/2610.30052, Section 4.1, Lemma 4.1, eq. (4.1), p. 12

import Mathlib

open MeasureTheory ProbabilityTheory Complex

namespace VSPSqrt
theorem lemma_4_1 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ) (k : ℕ) (hk : 1 ≤ k) (τ : ℝ) (hτ : 0 ≤ τ)
    (Q : Ω → ℂ) (α : Ω → ℝ) (hQ : MemLp Q (2 * k) P) (hα : MemLp α (2 * k) P)
    (hαm : StronglyMeasurable[m] α) (h0 : ∫ ω, Q ω ^ (2 * k) ∂P = 0)
    (hκ : ∀ l : ℕ, 1 ≤ l → l ≤ 2 * k →
      eLpNorm (P[fun ω => (Q ω - (α ω : ℂ)) ^ l | m]) ((2 * k : ENNReal) / l) P ≤
        ENNReal.ofReal ((l * τ) ^ l)) :
    eLpNorm α (2 * k) P ≤ ENNReal.ofReal (4 * Real.exp 1 * k * τ) ∧
      eLpNorm (P[fun ω => Q ω ^ k | m]) 2 P ≤ ENNReal.ofReal ((12 * k * τ) ^ k) := by sorry
end VSPSqrt

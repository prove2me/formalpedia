-- Prove2me | Theorems.hex_58.hex_1f.Thm_CreativeOwnership_lemma_3
-- name    : CreativeOwnership.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:53:39.821542+00:00
-- url     : https://prove2.me/theorems/581fe8cf-7e8a-5ae3-930f-c7f8b84a6bf2
-- title:
--   Lemma 3 — eventual bound $\|X_n\|\le(1+\delta)r_n$
-- statement:
--   In the setting of Theorem 1 (i.i.d. random vectors $X_1, X_2, \dots$ of $\mathbb R^d$ with a strictly positive density and uniform light tails), let $\bar F(t) = P(\|X_1\| > t)$, fix $K>0$ and let $r_n\ge0$ satisfy $\bar F(r_n) = K\log n/n$ for every $n$ with $K\log n/n\in(0,1]$. Then for every $\delta>0$, almost surely $\|X_n\|\le(1+\delta)r_n$ for all large $n$.
--
--   Differences from the source:
--   - encoding: X_1, X_2, … and C_n = {X_1, …, X_n} → X 0, X 1, … and corpus X n ω = {X 0 ω, …, X (n−1) ω}; reason: re-indexing from 0; every index in the statement is shifted accordingly, so no instance changes
--   - encoding: i.i.d. X_i with a strictly positive density; uniform light tails (Definition 6: ‖X‖ has increasing hazard rate, conditional angular density ≥ c) → IsCreativeProcess (measurable, iIndepFun, IdentDistrib with X 0, law = volume.withDensity f with f > 0 everywhere) and HasUniformLightTails of the law: t ↦ log P(‖X‖ > t) concave on [0, ∞) and P(‖X‖ ≥ r, X/‖X‖ ∈ A) ≥ c·λ(A)·P(‖X‖ ≥ r) for every measurable A of the unit sphere, λ = volume.toSphere; reason: log-concavity of the survival function is the equivalent form of an increasing hazard rate given in footnote 4 (p. 36) and used in the proof; a lower bound c on the conditional density w.r.t. λ is equivalent to the measure inequality for all measurable A; a positive density has an everywhere positive version
-- source:
--   arXiv:2602.12270v1, Lemma 3, p. 36 (PDF 36); Liang and Lu, Creative Ownership in the Age of AI, arXiv:2602.12270v1

import Mathlib
import Definitions.hex_30.hex_5a.Def_CreativeOwnership_Asymp_Process

open MeasureTheory Filter

namespace CreativeOwnership

/-- Lemma 3 (arXiv:2602.12270v1, p. 36), in the setting of Appendix F. Let `X 0, X 1, …` (the
paper's `X_1, X_2, …`) be the creative process of §4 with uniform light tails, and
`F̄(t) = P(‖X_1‖ > t)`. Fix `K > 0` and let `r_n ≥ 0` solve `F̄(r_n) = K log n / n` for every `n`
with `K log n / n ∈ (0, 1]`. Then for every `δ > 0`, almost surely `‖X_n‖ ≤ (1 + δ) r_n` for all
large `n` (with the shift of index: `‖X n‖ ≤ (1 + δ) r (n + 1)`). -/
theorem lemma_3 {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Creation d) (hX : IsCreativeProcess P X)
    (hult : HasUniformLightTails (P.map (X 0)))
    (K : ℝ) (hK : 0 < K) (r : ℕ → ℝ)
    (hr : ∀ n : ℕ, 0 < K * Real.log n / n → K * Real.log n / n ≤ 1 →
      0 ≤ r n ∧ (P {ω | r n < ‖X 0 ω‖}).toReal = K * Real.log n / n)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ‖X n ω‖ ≤ (1 + δ) * r (n + 1) := by sorry

end CreativeOwnership

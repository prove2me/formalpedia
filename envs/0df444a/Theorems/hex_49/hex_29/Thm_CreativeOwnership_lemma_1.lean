-- Prove2me | Theorems.hex_49.hex_29.Thm_CreativeOwnership_lemma_1
-- name    : CreativeOwnership.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:30.931578+00:00
-- url     : https://prove2.me/theorems/4929dd59-4fc2-5bba-af0d-ad37e728ed05
-- title:
--   Lemma 1 — new creations eventually lie in $(1+\varepsilon)\operatorname{conv}\{X_1,\dots,X_{n-1}\}$
-- statement:
--   In the setting of Theorem 1 (i.i.d. random vectors $X_1, X_2, \dots$ of $\mathbb R^d$ with a strictly positive density and uniform light tails), for every $\varepsilon>0$, almost surely there is $N$ such that $X_n \in (1+\varepsilon)K_{n-1}$ for all $n\ge N$, where $K_{n-1} = \operatorname{conv}\{X_1,\dots,X_{n-1}\}$ and the dilation is about the origin.
--
--   Differences from the source:
--   - encoding: X_1, X_2, … and C_n = {X_1, …, X_n} → X 0, X 1, … and corpus X n ω = {X 0 ω, …, X (n−1) ω}; reason: re-indexing from 0; every index in the statement is shifted accordingly, so no instance changes
--   - encoding: i.i.d. X_i with a strictly positive density; uniform light tails (Definition 6: ‖X‖ has increasing hazard rate, conditional angular density ≥ c) → IsCreativeProcess (measurable, iIndepFun, IdentDistrib with X 0, law = volume.withDensity f with f > 0 everywhere) and HasUniformLightTails of the law: t ↦ log P(‖X‖ > t) concave on [0, ∞) and P(‖X‖ ≥ r, X/‖X‖ ∈ A) ≥ c·λ(A)·P(‖X‖ ≥ r) for every measurable A of the unit sphere, λ = volume.toSphere; reason: log-concavity of the survival function is the equivalent form of an increasing hazard rate given in footnote 4 (p. 36) and used in the proof; a lower bound c on the conditional density w.r.t. λ is equivalent to the measure inequality for all measurable A; a positive density has an everywhere positive version
-- source:
--   arXiv:2602.12270v1, Lemma 1, p. 33 (PDF 33); Liang and Lu, Creative Ownership in the Age of AI, arXiv:2602.12270v1

import Mathlib
import Definitions.hex_30.hex_5a.Def_CreativeOwnership_Asymp_Process
import Definitions.hex_ab.hex_b4.Def_CreativeOwnership_Asymp_Ratio

open MeasureTheory
open scoped Pointwise

namespace CreativeOwnership

/-- Lemma 1 (arXiv:2602.12270v1, p. 33). Let `X 0, X 1, …` (the paper's `X_1, X_2, …`) be the
creative process of §4 (i.i.d., strictly positive density) with uniform light tails. For every
`ε > 0`, almost surely there is `N` such that for all `n ≥ N` the new creation lies in the
`(1 + ε)`-dilation about the origin of the convex hull of the previous ones:
`X_n ∈ (1 + ε) K_{n-1}`, `K_{n-1} = conv{X_1, …, X_{n-1}}` (here `X n ∈ (1 + ε) • conv(corpus X n)`,
`corpus X n = {X 0, …, X (n-1)}`). -/
theorem lemma_1 {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Creation d) (hX : IsCreativeProcess P X)
    (hult : HasUniformLightTails (P.map (X 0)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n ≥ N, X n ω ∈ (1 + ε) • convexHull ℝ (corpus X n ω) := by sorry

end CreativeOwnership

-- Prove2me | Theorems.hex_8a.hex_7f.Thm_PersuadeLearn_lemma_8
-- name    : PersuadeLearn.lemma_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:00:56.660954+00:00
-- url     : https://prove2.me/theorems/8a7f5efc-261b-571b-b401-3040520cb05c
-- title:
--   Lemma 8 — greedy-greedy leaves a first-order dominant remainder
-- statement:
--   Let $\mu_1$ be a positive finite measure and $\sigma$ a probability kernel. Let $\nu_1$ be the greedy measure of $\mu_1$ and $\nu'_1$ an interval measure of $\mu_1$; let $\nu_2,\nu'_2$ be the greedy measures of $\mu_2=\sigma\circ(\mu_1-\nu_1)$ and $\mu'_2=\sigma\circ(\mu_1-\nu'_1)$. Then $\mu'_2-\nu'_2\preceq_F\mu_2-\nu_2$.
--
--   Differences from the source:
--   - generalization: infinite Blackwell order preserving martingale, μ_1 its initial law → any probability kernel σ_1 and any positive finite μ_1; reason: the statement involves only μ_1 and σ_1, and the proof uses neither the Blackwell property nor the horizon; the theorem's use (μ ∈ Δ*(Γ)) needs positive measures
--   - encoding: ν̄ = l for the interval measure (Definition 3 (iii)) → ∫x dν = l·|ν|, so the zero measure counts as an interval measure; reason: the mean is undefined for |ν| = 0; Appendix C treats ν_t = 0 as an interval step
-- source:
--   Arieli, Babichenko, Shaiderman and Shi, Persuading while Learning, arXiv:2407.13964v1, Lemma 8, p. 24 (PDF 24)

import Mathlib
import Definitions.hex_5a.hex_95.Def_PersuadeLearn_Greedy
import Definitions.hex_13.hex_60.Def_PersuadeLearn_Interval
import Definitions.hex_d8.hex_1f.Def_PersuadeLearn_Domination

open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

/-- Lemma 8 (arXiv:2407.13964v1, Lemma 8, p. 24 (PDF 24)). Let `(ν_1, ν_2)` be the greedy policy
for the first two periods and `(ν'_1, ν'_2)` a policy whose first step `ν'_1` is an interval
measure of `μ_1` and whose second step `ν'_2` is greedy; with `μ_2 = σ_1 ∘ (μ_1 − ν_1)` and
`μ'_2 = σ_1 ∘ (μ_1 − ν'_1)`, one has `μ'_2 − ν'_2 ⪯_F μ_2 − ν_2`.

**Formalization Note.** The paper assumes an infinite Blackwell order preserving martingale; the
proof uses neither the Blackwell property nor the horizon, and the statement only involves
`μ_1` and `σ_1`, so it is stated for every probability kernel `σ_1` and every positive finite
`μ_1`. The interval first step may be the zero measure. -/
theorem lemma_8 (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1) (σ : Kernel Belief Belief)
    (hσ : IsProbKernel σ) (μ₁ : Measure Belief) [IsFiniteMeasure μ₁]
    (ν₁ ν₁' ν₂ ν₂' : Measure Belief) (h₁ : IsGreedyMeasure l μ₁ ν₁)
    (h₁' : IsIntervalMeasure l μ₁ ν₁') (h₂ : IsGreedyMeasure l ((μ₁ - ν₁).bind σ) ν₂)
    (h₂' : IsGreedyMeasure l ((μ₁ - ν₁').bind σ) ν₂') :
    FOSDLE ((μ₁ - ν₁').bind σ - ν₂') ((μ₁ - ν₁).bind σ - ν₂) := by sorry

end PersuadeLearn

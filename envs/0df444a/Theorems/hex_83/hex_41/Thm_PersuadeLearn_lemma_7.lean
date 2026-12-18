-- Prove2me | Theorems.hex_83.hex_41.Thm_PersuadeLearn_lemma_7
-- name    : PersuadeLearn.lemma_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:52:12.207185+00:00
-- url     : https://prove2.me/theorems/83412371-b3d0-55c0-a561-5948d4d4f463
-- title:
--   Lemma 7 — removing a less spread sub-measure leaves a more spread remainder
-- statement:
--   Let $\mu$ be a positive finite measure and $\nu,\nu'\le\mu$ with $\nu\preceq_B\nu'$ (so $|\nu|=|\nu'|$ and $\bar\nu=\bar\nu'$). Then $\mu-\nu'\preceq_B\mu-\nu$.
--
--   Differences from the source:
--   - generalization: the claim for the probability measure μ_1 → the claim for every positive finite measure μ; reason: the proof of Theorem 1 applies it to every remaining mass μ_t; a probability measure is a special case
--   - encoding: hypotheses |ν| = |ν′|, ν̄ = ν̄′ and ν ⪯_B ν′ → ν ⪯_B ν′ only; reason: a mean-preserving Markov kernel preserves mass and first moment, so the other two are implied
--   - encoding: Blackwell order on positive measures via normalization (|μ| = |ν| and μ/|μ| ⪯_B ν/|ν|) → existence of a mean-preserving Markov kernel κ with κ ∘ μ = ν; reason: equivalent for positive finite measures: such a kernel preserves mass and first moment, and the zero measure is related only to itself
-- source:
--   Arieli, Babichenko, Shaiderman and Shi, Persuading while Learning, arXiv:2407.13964v1, Lemma 7, p. 18 (PDF 18)

import Mathlib
import Definitions.hex_38.hex_5e.Def_PersuadeLearn_Blackwell

open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

/-- Lemma 7 (arXiv:2407.13964v1, Lemma 7, p. 18 (PDF 18)). If `ν, ν' ≤ μ` satisfy `|ν| = |ν'|`,
`ν̄ = ν̄'` and `ν ⪯_B ν'`, then `μ − ν' ⪯_B μ − ν`.

**Formalization Note.** Stated for every positive finite `μ` (the paper writes `μ_1`; the proof of
Theorem 1 applies it to every `μ_t`). The hypotheses `|ν| = |ν'|` and `ν̄ = ν̄'` are implied by
`ν ⪯_B ν'` (a mean-preserving Markov kernel preserves mass and first moment), so they are not
repeated. -/
theorem lemma_7 (μ : Measure Belief) [IsFiniteMeasure μ] (ν ν' : Measure Belief) (hν : ν ≤ μ)
    (hν' : ν' ≤ μ) (h : BlackwellLE ν ν') : BlackwellLE (μ - ν') (μ - ν) := by sorry

end PersuadeLearn

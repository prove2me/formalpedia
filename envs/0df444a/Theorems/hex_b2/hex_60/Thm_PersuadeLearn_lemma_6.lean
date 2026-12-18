-- Prove2me | Theorems.hex_b2.hex_60.Thm_PersuadeLearn_lemma_6
-- name    : PersuadeLearn.lemma_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:59:40.19503+00:00
-- url     : https://prove2.me/theorems/b26010f4-3aeb-5f1f-96f2-ee881dad36e8
-- title:
--   Lemma 6 — interval measures are Blackwell-minimal
-- statement:
--   Let $\tilde\nu$ be an interval measure of the positive finite measure $\mu$ (so $\int x\,d\tilde\nu=l|\tilde\nu|$). If $\nu'\le\mu$, $\int x\,d\nu'=l|\nu'|$ and $|\nu'|=|\tilde\nu|$, then $\tilde\nu\preceq_B\nu'$.
--
--   Differences from the source:
--   - generalization: the claim for the probability measure μ_1 → the claim for every positive finite measure μ; reason: the proof of Theorem 1 applies it to every remaining mass μ_t; a probability measure is a special case
--   - encoding: E[X_t | τ = t] ≥ l (and = l in Definition 3) → E[X_t ; τ = t] ≥ l·P(τ = t) (resp. =), so periods with P(τ = t) = 0 are allowed; reason: the conditional expectation is undefined on null events; Appendix C treats ν_t = 0 as an interval step
--   - encoding: Blackwell order on positive measures via normalization (|μ| = |ν| and μ/|μ| ⪯_B ν/|ν|) → existence of a mean-preserving Markov kernel κ with κ ∘ μ = ν; reason: equivalent for positive finite measures: such a kernel preserves mass and first moment, and the zero measure is related only to itself
-- source:
--   Arieli, Babichenko, Shaiderman and Shi, Persuading while Learning, arXiv:2407.13964v1, Lemma 6, p. 14 (PDF 14); proof p. 35

import Mathlib
import Definitions.hex_38.hex_5e.Def_PersuadeLearn_Blackwell
import Definitions.hex_13.hex_60.Def_PersuadeLearn_Interval

open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

/-- Lemma 6 (arXiv:2407.13964v1, Lemma 6, p. 14 (PDF 14); proof p. 35). Let `ν̃ ≤ μ` be the
measure of an interval stopping rule (stopping on `[y̲, ȳ]`, `ν̃̄ = l`). If `ν' ≤ μ` with
`ν̄' = l` and `|ν'| = |ν̃|`, then `ν̃ ⪯_B ν'`.

**Formalization Note.** Stated for every positive finite `μ` (the paper writes the probability
`μ_1`; the proof of Theorem 1 applies it to every `μ_t`). `ν̄' = l` is read multiplicatively. -/
theorem lemma_6 (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1) (μ : Measure Belief) [IsFiniteMeasure μ]
    (ν ν' : Measure Belief) (hν : IsIntervalMeasure l μ ν) (hν'μ : ν' ≤ μ)
    (hν' : firstMoment ν' = l * mass ν') (hmass : mass ν' = mass ν) :
    BlackwellLE ν ν' := by sorry

end PersuadeLearn

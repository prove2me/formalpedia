-- Prove2me | Theorems.hex_bf.hex_df.Thm_PersuadeLearn_proposition_2
-- name    : PersuadeLearn.proposition_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:01:34.793221+00:00
-- url     : https://prove2.me/theorems/bfdf11d8-5237-5681-aca5-55da87d59cd9
-- title:
--   Proposition 2 — a best interval policy exists
-- statement:
--   For every Markovian martingale ($X_1\sim\mu_1$, kernels $\sigma_t$), every horizon $T\in\mathbb N\cup\{\infty\}$ and every admissible weight sequence, there is an interval policy (in the mass-elimination formulation) whose value $\sum_t|\nu_t|w_t$ is at least that of every other interval policy.
--
--   Differences from the source:
--   - reading: "has an optimal interval policy" → an interval policy maximizing the sender's utility among interval policies; reason: Appendix C is titled "Existence of a Maximum for Interval Policies"; the reading "optimal among all policies" is false by Example 3
--   - generalization: standing assumption π < l (p. 7) → not assumed; reason: the compactness argument does not use it
--   - reading: w_t "a decreasing sequence" with w_{T+1} = 0 → w nonnegative and nonincreasing on the horizon, and w_t → 0 when T = ∞; reason: Example 1 allows w_2 = w_1; w_{T+1} = 0 with T = ∞ is the limit condition
--   - encoding: E[X_t | τ = t] ≥ l (and = l in Definition 3) → E[X_t ; τ = t] ≥ l·P(τ = t) (resp. =), so periods with P(τ = t) = 0 are allowed; reason: the conditional expectation is undefined on null events; Appendix C treats ν_t = 0 as an interval step
--   - encoding: interval policy of the martingale → interval policy of the mass-elimination formulation; reason: the proof (Appendix C) is in that formulation; Lemma 1 connects the two
-- source:
--   Arieli, Babichenko, Shaiderman and Shi, Persuading while Learning, arXiv:2407.13964v1, Proposition 2, p. 37 (PDF 37); Appendix C

import Mathlib
import Definitions.hex_13.hex_60.Def_PersuadeLearn_Interval

open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

/-- Proposition 2 (arXiv:2407.13964v1, Proposition 2, p. 37 (PDF 37); Appendix C, "Existence of
a Maximum for Interval Policies"). Every martingale has an optimal interval policy: among the
interval policies of the mass-elimination problem some one attains the supremum of the sender's
utility over interval policies, for every horizon `T` (finite or `∞`) and every admissible
weight sequence.

**Formalization Note.** "Optimal interval policy" is read as optimal among interval policies (the
literal reading "an interval policy optimal among all policies" is false by Example 3). The
standing assumption `π < l` is not needed. -/
theorem proposition_2 (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1) (μ₁ : Measure Belief)
    [IsProbabilityMeasure μ₁] (σ : ℕ → Kernel Belief Belief) [∀ t, IsMarkovKernel (σ t)]
    (T : ℕ∞) (hσ : IsMartingaleKernels T σ) (w : ℕ → ℝ) (hw : IsAdmissibleWeights T w) :
    ∃ μ ν : ℕ → Measure Belief, IsFeasibleSeq l μ₁ σ T μ ν ∧ IsIntervalSeq l T μ ν ∧
      ∀ μ' ν' : ℕ → Measure Belief, IsFeasibleSeq l μ₁ σ T μ' ν' → IsIntervalSeq l T μ' ν' →
        seqValue T w ν' ≤ seqValue T w ν := by sorry

end PersuadeLearn

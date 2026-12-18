-- Prove2me | Theorems.hex_50.hex_96.Thm_ShapleyFair_theorem_3_8
-- name    : ShapleyFair.theorem_3_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:45.327394+00:00
-- url     : https://prove2.me/theorems/5096bdd8-c13e-51fd-bc1f-d1114266cf8c
-- title:
--   Theorem 3.8 — near-optimal SVF via the Appendix A estimator
-- statement:
--   Two clauses. Running time: sampling the Appendix A number of shared uniform permutations and solving program (6) takes at most $c(n+m+1/\epsilon+\log(1/\delta)+1)^d$ unit-cost steps (welfare queries and the solution of program (6) count one step each), for constants independent of the instance. Guarantee: for a concave instance and $\epsilon,\delta\in(0,1)$, with probability at least $1-\delta$, every optimal solution of program (6) built from the estimates has a feasible allocation component that is $(1+\epsilon)\alpha^*$-SVF.
--
--   Differences from the source:
--   - reading: computable in time polynomial in n, m, 1/ε and log(1/δ), with no machine model → samplingAlgorithmCost (the estimator's unit-cost steps plus one step for solving program (6)) is at most c(n + m + 1/ε + log(1/δ) + 1)^d for constants c, d independent of the instance; reason: p. 14 says program (6) is solved efficiently by standard convex optimization and Appendix A (p. 23) assumes such concave programs are polynomial-time primitives; the source has no bit model for real-valued concave valuations.
--   - reading: an allocation computed from the optimal solution → every optimal solution of program (6); reason: the program may have multiple optima and the proof applies to every one; if no optimum exists the universal clause is empty, as recorded in MODERATION_NOTES.md.
--   - encoding: the printed real-valued sample count T → its natural-number ceiling; reason: a sample tuple has integral length.
--   - encoding: α* is the attained minimum of utility ratios → the infimum of feasible factors in the division-free SVF predicate; reason: this avoids division by zero and agrees with the source optimum on continuous instances.
-- source:
--   arXiv:2606.16743v1, Theorem 3.8, p. 14 and Appendix A, pp. 23-24

import Definitions.hex_ef.hex_84.Def_ShapleyFair_SamplingModel

noncomputable section

namespace ShapleyFair

/-- Theorem 3.8 for the Appendix A sample estimator followed by program (6). The first clause is
the running time in the unit-cost oracle model (`samplingAlgorithmCost`: welfare queries and one
solution of program (6) cost one step each), polynomial in `n, m, 1/ε, log(1/δ)` with constants
independent of the instance; the second is the probability guarantee for every optimum. -/
theorem theorem_3_8 :
    (∃ c d : ℕ, ∀ n m : ℕ, ∀ ε δ : ℝ, 0 < n → 0 < ε ∧ ε < 1 → 0 < δ ∧ δ < 1 →
      (samplingAlgorithmCost n (sampleCount n ε δ) : ℝ) ≤
        c * ((n : ℝ) + m + 1 / ε + Real.log (1 / δ) + 1) ^ d) ∧
    ∀ {n m : ℕ}, 0 < n → ∀ I : Instance n m, IsConcaveInstance I → ∀ ε δ : ℝ,
    0 < ε ∧ ε < 1 → 0 < δ ∧ δ < 1 →
    let T := sampleCount n ε δ
    uniformProbability {ω : SampleSpace n T | ∀ x ell,
      IsCPOptimal I (sampleEstimate I ω) x ell →
      Feasible x ∧ IsSVF I ((1 + ε) * optimalRatio I) x} ≥
      1 - δ := by sorry

end ShapleyFair

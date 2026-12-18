-- Prove2me | Theorems.hex_76.hex_23.Thm_ShapleyFair_lemma_3_7
-- name    : ShapleyFair.lemma_3_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:56.071388+00:00
-- url     : https://prove2.me/theorems/7623836c-4c51-5d26-9ba4-fb37cbc1e235
-- title:
--   Lemma 3.7 — simultaneous multiplicative Shapley estimation
-- statement:
--   Two clauses. Running time: the Appendix A estimator with $T=\lceil9n^2(\ln(2n)-\ln\delta)/(2\epsilon^2)\rceil$ samples takes at most $c(n+m+1/\epsilon+\log(1/\delta)+1)^d$ unit-cost steps (one per welfare query, permutation entry or arithmetic operation), for constants $c,d$ independent of the instance. Accuracy: for every concave instance with $n\ge1$ and $\epsilon,\delta\in(0,1)$, with probability at least $1-\delta$ the estimates satisfy $(1-\epsilon)\phi_i\le\widetilde\phi_i\le(1+\epsilon)\phi_i$ for every agent.
--
--   Differences from the source:
--   - generalization: we can compute an estimate ϕ̃_i for each agent → the specific Appendix A estimator: the average of marginal contributions over T = ⌈9n²(ln 2n − ln δ)/(2ε²)⌉ uniform permutations shared by all agents; reason: a specific estimator with the guarantee witnesses the existence claim, so the Lean statement specializes to the source.
--   - reading: computable in time polynomial in n, m, 1/ε and log(1/δ), with no machine model → estimatorCost (unit-cost oracle model: one step per welfare query f(S), permutation entry and real arithmetic operation) is at most c(n + m + 1/ε + log(1/δ) + 1)^d for constants c, d independent of the instance; reason: Appendix A (p. 23) assumes coalition welfare maximization is polynomial-time and counts the algorithm in such evaluations; the source has no bit model for real-valued concave valuations.
--   - encoding: the printed real-valued sample count T → its natural-number ceiling; reason: a sample tuple has integral length.
-- source:
--   arXiv:2606.16743v1, Lemma 3.7, p. 14

import Definitions.hex_ef.hex_84.Def_ShapleyFair_SamplingModel

noncomputable section

namespace ShapleyFair

/-- Lemma 3.7, with the estimator fixed to the Appendix A sample average. The first clause is the
running time in the unit-cost oracle model of Appendix A (`estimatorCost`), polynomial in
`n, m, 1/ε, log(1/δ)` with constants independent of the instance; the second is the accuracy. -/
theorem lemma_3_7 :
    (∃ c d : ℕ, ∀ n m : ℕ, ∀ ε δ : ℝ, 0 < n → 0 < ε ∧ ε < 1 → 0 < δ ∧ δ < 1 →
      (estimatorCost n (sampleCount n ε δ) : ℝ) ≤
        c * ((n : ℝ) + m + 1 / ε + Real.log (1 / δ) + 1) ^ d) ∧
    ∀ {n m : ℕ}, 0 < n → ∀ I : Instance n m, IsConcaveInstance I → ∀ ε δ : ℝ,
    0 < ε ∧ ε < 1 → 0 < δ ∧ δ < 1 →
    let T := sampleCount n ε δ
    uniformProbability {ω : SampleSpace n T | ∀ i,
      (1 - ε) * shapleyValue I i ≤ sampleEstimate I ω i ∧
      sampleEstimate I ω i ≤ (1 + ε) * shapleyValue I i} ≥
      1 - δ := by sorry

end ShapleyFair

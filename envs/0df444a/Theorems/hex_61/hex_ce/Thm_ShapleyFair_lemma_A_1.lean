-- Prove2me | Theorems.hex_61.hex_ce.Thm_ShapleyFair_lemma_A_1
-- name    : ShapleyFair.lemma_A_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:50.46886+00:00
-- url     : https://prove2.me/theorems/61ce97d6-b84e-51c7-beac-73e82453bd63
-- title:
--   Lemma A.1 — one sampled Shapley estimate concentrates
-- statement:
--   For a concave instance, fixed agent, $\epsilon>0$, and $\delta\in(0,1)$, the Appendix A average of $T=\lceil9n^2(\ln(2n)-\ln\delta)/(2\epsilon^2)\rceil$ independent uniform-permutation marginal contributions lies between $(1-\epsilon/3)\phi_i$ and $(1+\epsilon/3)\phi_i$ with probability at least $1-\delta/n$.
--
--   Differences from the source:
--   - encoding: the printed real-valued sample count $T$ → its natural-number ceiling; reason: a sample tuple has integral length and the ceiling preserves the stated concentration bound.
--   - encoding: i.i.d. uniform permutations → the finite uniform law on a function from `Fin T` to permutations; reason: uniformity on the function space is exactly the product of the independent uniform coordinate laws.
-- source:
--   arXiv:2606.16743v1, Lemma A.1, p. 23

import Definitions.hex_ef.hex_84.Def_ShapleyFair_SamplingModel

noncomputable section

namespace ShapleyFair

/-- Lemma A.1 for the Appendix A estimator and its exact sample count. -/
theorem lemma_A_1 {n m : ℕ} (hn : 0 < n) (I : Instance n m)
    (hI : IsConcaveInstance I) (i : Fin n) (ε δ : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ ∧ δ < 1) :
    let T := sampleCount n ε δ
    uniformProbability {ω : SampleSpace n T |
      (1 - ε / 3) * shapleyValue I i ≤ sampleEstimate I ω i ∧
      sampleEstimate I ω i ≤ (1 + ε / 3) * shapleyValue I i} ≥
      1 - δ / n := by sorry

end ShapleyFair

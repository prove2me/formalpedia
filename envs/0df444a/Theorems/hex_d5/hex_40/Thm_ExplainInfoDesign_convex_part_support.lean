-- Prove2me | Theorems.hex_d5.hex_40.Thm_ExplainInfoDesign_convex_part_support
-- name    : ExplainInfoDesign.convex_part_support
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:07:24.689093+00:00
-- url     : https://prove2.me/theorems/d540ab49-72e2-582d-86f3-f8d046bc6e9b
-- title:
--   A convex-partitional signal is supported in a box around its posterior mean
-- statement:
--   Let $F$ be the uniform prior on $[0,1]^m$ and let $\pi$ be a $K$-convex-partitional policy (Definition 4.2): $[0,1]^m$ is covered by convex parts $P_1,\dots,P_K$ with pairwise disjoint interiors, signal $s$ is sent only on $P_s$, and with probability one on the interior of $P_s$. Let $s$ be a signal with $\Pr(s)>0$ and posterior mean $\mu=\mu_s$. Then every state $\theta\in[0,1]^m$ at which $s$ is sent with positive probability satisfies, for every coordinate $k$,
--   $$\theta_k\le (m+1)\,\mu_k\qquad\text{and}\qquad 1-\theta_k\le (m+1)\,(1-\mu_k).$$
--
--   Under the uniform prior the posterior mean of $s$ is the centroid of $P_s$ (the boundary of a convex set is Lebesgue-null), so this is Lemma C.1 applied to $P_s$. It bounds the probability of all signals whose posterior means lie in a common small region, the key estimate in the proof of Lemma 4.6.
-- source:
--   Chen, Lin, Tang, Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, https://arxiv.org/abs/2508.14196v4, Lemma C.1 (p. 36) applied in the proof of Lemma 4.6 (pp. 36-39)

import Mathlib
import Definitions.hex_6a.hex_9a.Def_ExplainInfoDesign_ConvexPartitional
open MeasureTheory Set

namespace ExplainInfoDesign

theorem convex_part_support (m : ℕ) {K : ℕ} (π : Scheme (Fin m → ℝ) K)
    (hπ : IsConvexPartitional (cube m) π) (s : Fin K) (hs : 0 < sigProb (unifCube m) π s) :
    ∀ θ ∈ cube m, π.sig s θ ≠ 0 → ∀ k : Fin m,
      θ k ≤ ((m : ℝ) + 1) * postMean (unifCube m) π s k ∧
      1 - θ k ≤ ((m : ℝ) + 1) * (1 - postMean (unifCube m) π s k) := by sorry

end ExplainInfoDesign

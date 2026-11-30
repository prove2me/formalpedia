-- Prove2me | Theorems.hex_74.hex_28.Thm_ConvexAlternative_exists_common_nonpos
-- name    : ConvexAlternative.exists_common_nonpos
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:21:53.62895+00:00
-- url     : https://prove2.me/theorems/742807a4-329d-482c-a1cf-10437f99416b
-- title:
--   Finite convex alternative (minimax for convex functions)
-- statement:
--   Let $K$ be a nonempty compact convex subset of a real topological vector space and let $g_1,\dots,g_n:K\to\mathbb R$ be continuous convex functions. Suppose that for every probability vector $w$ (so $w_i\ge0$, $\sum_iw_i=1$) and every $\varepsilon>0$ there is $x\in K$ with
--   $$\sum_{i=1}^n w_i\,g_i(x)\le\varepsilon .$$
--   Then there is a single point $x\in K$ with $g_i(x)\le0$ for every $i$.
--
--   This is the minimax step used in the proofs of Lemma 4.7 and Theorem 4.2 (Section A): applying Sion's (or von Neumann's) minimax theorem to $\Phi(x,w)=\sum_iw_ig_i(x)$, convex in $x$ and affine in $w$, gives $\min_x\max_w\Phi=\max_w\min_x\Phi\le0$.
-- source:
--   Dimitar Chakarov, Sepideh Mahabadi, Yury Makarychev, Ali Vakilian, Bourgain's Theorem for a Union of Euclidean Metric Spaces, STOC 2027 submission #699 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/699.pdf, proof of Lemma 4.7, p. 19, and Appendix A, p. 30 (minimax over the probability simplex on pairs)

import Mathlib

set_option autoImplicit false

namespace ConvexAlternative

/-- Finite convex alternative: if every probability mixture of finitely many continuous convex
functions on a nonempty compact convex set takes arbitrarily small values, then all of them are
simultaneously nonpositive at one point. -/
theorem exists_common_nonpos {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {ι : Type*} [Fintype ι]
    (K : Set E) (hK : IsCompact K) (hKc : Convex ℝ K) (hKne : K.Nonempty)
    (g : ι → E → ℝ) (hg : ∀ i, ContinuousOn (g i) K) (hgc : ∀ i, ConvexOn ℝ K (g i))
    (h : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      ∀ ε : ℝ, 0 < ε → ∃ x ∈ K, ∑ i, w i * g i x ≤ ε) :
    ∃ x ∈ K, ∀ i, g i x ≤ 0 := by sorry

end ConvexAlternative

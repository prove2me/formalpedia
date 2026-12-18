-- Prove2me | Theorems.hex_a8.hex_70.Thm_ExplainInfoDesign_centroid_coord_bounds
-- name    : ExplainInfoDesign.centroid_coord_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:07:25.167176+00:00
-- url     : https://prove2.me/theorems/a870405a-cdc8-5760-80ae-a8b40f18109d
-- title:
--   Coordinates of a convex set are at most $(m+1)$ times its centroid
-- statement:
--   Let $S\subseteq[0,1]^m$ be a convex set of positive volume and let $\mu=\mathrm{Vol}(S)^{-1}\int_S x\,dx$ be its centroid. Then for every point $p\in S$ and every coordinate $k\in[m]$,
--   $$p_k\le (m+1)\,\mu_k\qquad\text{and}\qquad 1-p_k\le (m+1)\,(1-\mu_k).$$
--
--   The first inequality is Lemma C.1 of the paper (a consequence of the Minkowski–Radon inequality, or of the homothety bound $\mathrm{Vol}(S\cap\{x_k>t\})\ge(1-t/p_k)^m\mathrm{Vol}(S)$); the second is the same statement after the reflection $x_k\mapsto1-x_k$. Together they confine $S$ to a box around its centroid whose side in coordinate $k$ is $(m+1)\min(\mu_k,1-\mu_k)$, which is what the volume accounting in the proof of Lemma 4.6 uses.
-- source:
--   Chen, Lin, Tang, Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, https://arxiv.org/abs/2508.14196v4, Lemma C.1 (p. 36), both-sided form

import Mathlib
import Definitions.hex_04.hex_22.Def_ExplainInfoDesign_Centroid
open MeasureTheory Set

namespace ExplainInfoDesign

theorem centroid_coord_bounds (m : ℕ) (S : Set (Fin m → ℝ)) (hS : Convex ℝ S) (hSc : S ⊆ cube m)
    (hvol : 0 < volume S) : ∀ p ∈ S, ∀ k : Fin m,
      p k ≤ ((m : ℝ) + 1) * centroid S k ∧ 1 - p k ≤ ((m : ℝ) + 1) * (1 - centroid S k) := by sorry

end ExplainInfoDesign

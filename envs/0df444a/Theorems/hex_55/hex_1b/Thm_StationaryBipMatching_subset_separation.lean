-- Prove2me | Theorems.hex_55.hex_1b.Thm_StationaryBipMatching_subset_separation
-- name    : StationaryBipMatching.subset_separation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:08:53.211269+00:00
-- url     : https://prove2.me/theorems/551bceb9-f2ac-5775-86b4-ad85d6409ab7
-- title:
--   Prefix separation for the exponential capacity constraints
-- statement:
--   Let $I$ be finite, let $w_i>0$ and $v_i\in\mathbb R$, and for each $j\in I$ put $B_j=\{i:v_i/w_i\ge v_j/w_j\}$. Then
--   $$
--   \bigl[\forall A\subseteq I,\ \sum_{i\in A}v_i\le1-e^{-\sum_{i\in A} w_i}\bigr]
--   \quad\Longleftrightarrow\quad
--   \bigl[\forall j\in I,\ \sum_{i\in B_j}v_i\le1-e^{-\sum_{i\in B_j}w_i}\bigr].
--   $$
--   For a fixed online type, taking the normalized match rates as $v_i$ and the offered loads as $w_i$ reduces the exponential family of LP constraints to at most $|I|$ checks. Equal ratios can be grouped together.
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, https://arxiv.org/pdf/2411.08218v1, Appendix C.2, p. 30, Eq. (33) and the concluding prefix test; also Appendix E.1, constraint (55).

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

open Finset Real

theorem StationaryBipMatching.subset_separation {ι : Type*} [Fintype ι] [DecidableEq ι] (v w : ι → ℝ)
    (hw : ∀ i, 0 < w i) :
    (∀ A : Finset ι, ∑ i ∈ A, v i ≤ 1 - exp (-(∑ i ∈ A, w i))) ↔
      ∀ j : ι, let B := univ.filter (fun i => v j / w j ≤ v i / w i)
               ∑ i ∈ B, v i ≤ 1 - exp (-(∑ i ∈ B, w i)) := by sorry

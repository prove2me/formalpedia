-- Prove2me | Theorems.hex_54.hex_37.Thm_FrobeniusIdentityMinor_identity_submatrix_rank_bound
-- name    : FrobeniusIdentityMinor.identity_submatrix_rank_bound
-- status  : Proved
-- author  : @studer
-- created : 2026-12-12T16:28:05.016983+00:00
-- url     : https://prove2.me/theorems/5437e5f4-85bf-575d-8439-d77e713534f3
-- title:
--   Frobenius approximation lower bound from an identity submatrix
-- statement:
--   Let $A$ and $B$ be matrices of the same shape over $\mathbb R$ or $\mathbb C$. Suppose that selecting $k$ distinct rows and $k$ distinct columns of $A$, in specified orders, gives the $k\times k$ identity. Then
--   $$
--   \|A-B\|_F^2\ \ge\ k-\operatorname{rank}(B).
--   $$
--   Here the squared Frobenius norm is the sum of the squared norms of the entries. The Lean statement uses the common interface for real and complex scalars.
-- source:
--   An elementary approximate-rank lemma (Lean handoff R30, §1). The proof uses rank-nullity and Bessel’s inequality.

import Mathlib
open scoped BigOperators

theorem FrobeniusIdentityMinor.identity_submatrix_rank_bound {𝕜 : Type*} [RCLike 𝕜]
    {m n k : Type*} [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
    (A B : Matrix m n 𝕜) (r : k ↪ m) (c : k ↪ n)
    (hA : A.submatrix r c = (1 : Matrix k k 𝕜)) :
    (Fintype.card k : ℝ) - (B.rank : ℝ) ≤
      ∑ i : m, ∑ j : n, ‖(A - B) i j‖ ^ 2 := by sorry

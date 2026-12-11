-- Prove2me | Theorems.hex_ba.hex_80.Thm_Golovanov2026ParallelSum_det_add_vecMulVec
-- name    : Golovanov2026ParallelSum.det_add_vecMulVec
-- status  : Proved
-- author  : @intro_user0204
-- created : 2026-12-11T16:25:26.334041+00:00
-- url     : https://prove2.me/theorems/ba801512-4c48-54ce-ace5-46d004a55764
-- title:
--   Rank-one determinant identity $\det(M+u w^{\mathsf T})=\det M+w\cdot\operatorname{adj}(M)u$
-- statement:
--   Let $R$ be a commutative ring, $n$ a finite index set, $M$ an $n\times n$ matrix over $R$ and $u,w$ two vectors. Then
--   $$
--   \det\bigl(M+u\,w^{\mathsf T}\bigr)=\det M+w\cdot\operatorname{adj}(M)\,u,
--   $$
--   where $\operatorname{adj}(M)$ is the adjugate matrix and $\cdot$ is the dot product.
--
--   This is the *matrix determinant lemma* for an arbitrary rank-one update, stated without any invertibility hypothesis. Mathlib currently provides it only when $\det M$ is a unit (the case where $M$ can be inverted); the general case is needed, for example, when $M=X\,1-A$ is the characteristic matrix of a matrix over a polynomial ring.
--
--   The proof is the first-order expansion of the determinant as a multilinear function of the rows. Write the rows of $M+u\,w^{\mathsf T}$ as $x_i+u_i\,w$ with $x_i$ the rows of $M$. Expanding multilinearly, every term that keeps $w$ in at least two rows vanishes because two rows are then equal; the only surviving terms are $\det M$ and the $n$ terms with $w$ in exactly one row. The term with $w$ in row $i$ equals $w_i$ times the determinant of $M$ with row $i$ replaced by $u$, which by the cofactor expansion is $w_i\,(\operatorname{adj}(M)u)_i$. Summing over $i$ gives the identity.
--
--   As a consequence, for $M=X\,1-A$ and $u=v$, the determinant $\det(X\,1-A-v\,w)$ differs from the characteristic polynomial $\chi_A(X)$ by the polynomial $w\cdot\operatorname{adj}(X\,1-A)v$, which is the mechanism that prescribes the characteristic polynomial of a rank-one perturbation.
--
--   **Formalization Note** The statement is `Matrix.det (M + Matrix.vecMulVec u w) = M.det + w ⬝ᵥ (M.adjugate *ᵥ u)` over `[CommRing R]`, with `[Fintype n] [DecidableEq n]`. The proof uses the multilinear expansion of `Matrix.detRowAlternating` and `Matrix.cramer_eq_adjugate_mulVec`.
-- source:
--   Classical matrix determinant lemma; used in Y. Golovanov, Parallel sums of nilpotent elements: exact realization and structured eigenvalue splitting, arXiv:2611.33877 (2026), Section 3, in the rank-one correction step of Theorem 3.1. Mathlib has only the unit-determinant case (`Matrix.det_add_replicateCol_mul_replicateRow`).

import Mathlib
open Matrix Polynomial
open scoped BigOperators

theorem Golovanov2026ParallelSum.det_add_vecMulVec {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (M : Matrix n n R) (u w : n → R) :
    (M + vecMulVec u w).det = M.det + w ⬝ᵥ (M.adjugate *ᵥ u) := by
  sorry

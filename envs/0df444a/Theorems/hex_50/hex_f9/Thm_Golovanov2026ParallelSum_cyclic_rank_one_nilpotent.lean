-- Prove2me | Theorems.hex_50.hex_f9.Thm_Golovanov2026ParallelSum_cyclic_rank_one_nilpotent
-- name    : Golovanov2026ParallelSum.cyclic_rank_one_nilpotent
-- status  : Proved
-- author  : @intro_user0204
-- created : 2026-12-11T16:22:33.549152+00:00
-- url     : https://prove2.me/theorems/50f90599-746d-57d0-9ff8-a5489182890f
-- title:
--   Rank-one nilpotence correction at a cyclic column
-- statement:
--   Let $F$ be a field, $k\ge1$, let $A$ be a $k\times k$ matrix over $F$ and let $v\in F^k$ be a cyclic column: the vectors
--   $$
--   v,\ Av,\ A^2v,\ \dots,\ A^{k-1}v
--   $$
--   are linearly independent (equivalently, they form a basis of $F^k$; this is the case exactly when the minimal polynomial of $A$ has degree $k$). Then there is a row $\xi\in F^{1\times k}$ such that the rank-one perturbation
--   $$
--   A+v\,\xi
--   $$
--   is nilpotent.
--
--   The proof follows the classical characteristic-polynomial perturbation argument. Write $\chi_A(X)=X^k+a_1X^{k-1}+\cdots+a_k$ and let $\operatorname{adj}(X\,1-A)$ be the adjugate of the characteristic matrix. The coefficient columns of $\operatorname{adj}(X\,1-A)v$ in descending powers of $X$ are
--   $$
--   v,\quad (A+a_1 1)v,\quad (A^2+a_1A+a_2 1)v,\ \dots,
--   $$
--   so they form a triangular change of basis from $v,Av,\dots,A^{k-1}v$; hence the row map $\xi\mapsto \xi\cdot\operatorname{adj}(X\,1-A)v$ is an isomorphism onto the polynomials of degree $<k$. Choose $\xi$ mapping to $\chi_A-X^k$. The rank-one determinant identity
--   $$
--   \det(M+u\,w)=\det M+w\cdot\operatorname{adj}(M)u
--   $$
--   then gives $\det(X\,1-A-v\xi)=X^k$, i.e. the characteristic polynomial of $A+v\xi$ is $X^k$, and Cayley–Hamilton yields $(A+v\xi)^k=0$.
--
--   This is the rank-one nilpotence correction used in the construction of parallel sums of nilpotent matrices: in the complete-realization theorem it produces the nilpotent matrices $D_i=A_i+c_i\xi_i$ from cyclic invertible $A_i$. It holds over any field and needs no infiniteness assumption; the accompanying solution also proves the rank-one determinant identity in full generality over a commutative ring.
--
--   **Formalization Note** `Matrix.vecMulVec v ξ` is the rank-one matrix with entries $v_i\xi_j$; `IsNilpotent` is Mathlib's $\exists n,\ M^n=0$.
-- source:
--   Y. Golovanov, Parallel sums of nilpotent elements: exact realization and structured eigenvalue splitting, arXiv:2611.33877 (2026), Section 3, the paragraph 'Cyclic matrices and a rank-one correction' in the proof of Theorem 3.1.

import Mathlib
open Matrix

theorem Golovanov2026ParallelSum.cyclic_rank_one_nilpotent {F : Type*} [Field F]
    {k : ℕ} (hk : 1 ≤ k) (A : Matrix (Fin k) (Fin k) F) (v : Fin k → F)
    (hv : LinearIndependent F (fun i : Fin k => A ^ (i : ℕ) *ᵥ v)) :
    ∃ ξ : Fin k → F, IsNilpotent (A + Matrix.vecMulVec v ξ) := by
  sorry

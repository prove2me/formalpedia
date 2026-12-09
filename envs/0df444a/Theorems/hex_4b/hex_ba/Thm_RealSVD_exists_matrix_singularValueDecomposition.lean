-- Prove2me | Theorems.hex_4b.hex_ba.Thm_RealSVD_exists_matrix_singularValueDecomposition
-- name    : RealSVD.exists_matrix_singularValueDecomposition
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-09T01:18:52.84629+00:00
-- url     : https://prove2.me/theorems/4bba2f68-a574-5217-858c-3dc459124f7a
-- title:
--   Singular value decomposition of a square real matrix: $T = U\,\Sigma\,V^{\mathsf T}$
-- statement:
--   Every square real matrix admits a singular value decomposition. For a real $n\times n$ matrix $T$ there are orthogonal matrices $U$ and $V$ and a vector $s\in\mathbb R^{n}$ with $s_i\ge 0$ such that
--   $$T = U\,\operatorname{diag}(s)\,V^{\mathsf T}.$$
--
--   No rank hypothesis is needed: zero singular values are allowed, so the statement covers singular and rank-deficient matrices. Equivalently, the columns of $U$ and of $V$ are orthonormal bases $(u_i)$, $(v_i)$ with $T v_i = s_i u_i$ for every $i$.
--
--   The proof diagonalises the symmetric positive semidefinite Gram matrix $T^{\mathsf T}T$ (spectral theorem), takes the nonnegative square roots of its eigenvalues as the singular values, sends $v_i\mapsto Tv_i/\|Tv_i\|$ on the nonzero spectrum, and completes that orthonormal family to a basis of the kernel of $T^{\mathsf T}T$ by an arbitrary orthonormal completion. An oriented variant with $\det U=\det V=1$ is proved by the same construction; it is what the local-unitary normal form for two-qubit states needs, since every rotation of $\mathrm{SO}(3)$ must come from a unitary.
-- source:
--   Standard linear algebra (singular value decomposition). Mathlib has the singular values of a matrix but no decomposition theorem; this is the missing statement, used in the canonical-form theorem for two-qubit states (Dong-Jiang-Qin-Yao-Zhou, arXiv:2609.39318, Proposition 2.28).

import Mathlib

open scoped Matrix BigOperators InnerProductSpace

theorem RealSVD.exists_matrix_singularValueDecomposition {n : Type*} [Fintype n] [DecidableEq n]
    (T : Matrix n n ℝ) :
    ∃ U V : Matrix n n ℝ, ∃ s : n → ℝ,
      U ∈ Matrix.unitaryGroup n ℝ ∧ V ∈ Matrix.unitaryGroup n ℝ ∧
      (∀ i, 0 ≤ s i) ∧ T = U * Matrix.diagonal s * Vᵀ := by sorry

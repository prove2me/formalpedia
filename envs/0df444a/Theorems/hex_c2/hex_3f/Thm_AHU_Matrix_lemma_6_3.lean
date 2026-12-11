-- Prove2me | Theorems.hex_c2.hex_3f.Thm_AHU_Matrix_lemma_6_3
-- name    : AHU.Matrix.lemma_6_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:53:13.417484+00:00
-- url     : https://prove2.me/theorems/c23fb724-7d4f-56b3-8964-b5c07db145c7
-- title:
--   Lemma 6.3 — a triangular matrix has det = Π A[i,i] and is nonsingular iff no diagonal entry is zero
-- statement:
--   If $A$ is a square ($n\times n$) upper or lower triangular matrix over a field, then (a) $\det(A)=\prod_i A[i,i]$, and (b) $A$ is nonsingular ($\det(A)\ne 0$) if and only if no element on the main diagonal is zero.
--
--   Differences from the source: none.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Lemma 6.3, p. 229

import Mathlib
import Definitions.hex_fd.hex_35.Def_AHU_Matrix_IsUpperTriangular

namespace AHU.Matrix

/-- Lemma 6.3 (p. 229), Aho, Hopcroft & Ullman (1974): if `A` is a square upper or lower
triangular matrix over a field, then (a) `det(A) = Π_i A[i, i]`, and (b) `A` is nonsingular
(`det(A) ≠ 0`, p. 229) if and only if no element on the main diagonal is zero. -/
theorem lemma_6_3 {K : Type*} [Field K] {n : ℕ} (A : _root_.Matrix (Fin n) (Fin n) K)
    (hA : IsUpperTriangular A ∨ IsLowerTriangular A) :
    A.det = ∏ i : Fin n, A i i ∧ (A.det ≠ 0 ↔ ∀ i : Fin n, A i i ≠ 0) := by sorry

end AHU.Matrix

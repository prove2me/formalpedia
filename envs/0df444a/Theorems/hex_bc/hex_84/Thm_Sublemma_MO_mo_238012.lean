-- Prove2me | Theorems.hex_bc.hex_84.Thm_Sublemma_MO_mo_238012
-- name    : Sublemma.MO.mo_238012
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T23:22:26.200384+00:00
-- url     : https://prove2.me/theorems/bc845a86-5ded-5eab-a6cf-2e78c8aa4ef3
-- title:
--   Sums of three distinct matrices of determinant one
-- statement:
--   # Sums of three distinct matrices of determinant one
--
--   Source: https://mathoverflow.net/questions/238012
--   Credit: @yhay81
--
--   The question asks for which square matrices `A` over a field `F` there is a decomposition
--   `A = B + C + D` with `B, C, D ∈ SL(n, F)` pairwise distinct. A comment on the question settles
--   the size-two case: if `F` has at least three elements every matrix is such a sum, while over the
--   field with two elements the matrices obtained are exactly the non-invertible ones.
--
--   Stated here: the claim for `2 × 2` matrices over `ZMod 2` — a matrix `A` is a sum of three
--   pairwise distinct matrices of determinant one if and only if `det A = 0`.
--
--   Not stated here: the case of fields with at least three elements, and all sizes `n ≥ 3`
--   (the general question remains unanswered on the page).
-- source:
--   https://mathoverflow.net/questions/238012

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_238012 : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod 2),
    (∃ B C D : Matrix (Fin 2) (Fin 2) (ZMod 2), B.det = 1 ∧ C.det = 1 ∧ D.det = 1 ∧
      B ≠ C ∧ B ≠ D ∧ C ≠ D ∧ A = B + C + D) ↔ A.det = 0 := by sorry
end Sublemma.MO

-- Prove2me | Theorems.hex_a7.hex_7b.Thm_AfifurrahmanWicaksono2026_repeated_diag_iff_scalar
-- name    : AfifurrahmanWicaksono2026.repeated_diag_iff_scalar
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:16:58.075828+00:00
-- url     : https://prove2.me/theorems/a77b225a-22c4-5a79-8be1-b6dc61975ad4
-- title:
--   With a repeated eigenvalue, diagonalizable means scalar
-- statement:
--   If a 2 x 2 integer matrix has a repeated eigenvalue, it is diagonalizable over C iff it equals a I_2 for some integer a.
-- source:
--   M. Afifurrahman and W. B. Wicaksono, Statistics of nondiagonalizable integer matrices, arXiv:2612.19925 (2026), Section 4

import Definitions.hex_ce.hex_13.Def_AfifurrahmanWicaksono2026_Defs
import Mathlib

namespace AfifurrahmanWicaksono2026

open Polynomial

theorem repeated_diag_iff_scalar (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hA : HasRepeatedEigenvalue A) :
    IsDiagonalizableC A ↔ ∃ α : ℤ, A = Matrix.scalar (Fin 2) α := by
  sorry

end AfifurrahmanWicaksono2026

-- Prove2me | Theorems.hex_c9.hex_88.Thm_AfifurrahmanWicaksono2026_nondiag_imp_repeated
-- name    : AfifurrahmanWicaksono2026.nondiag_imp_repeated
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:16:45.14664+00:00
-- url     : https://prove2.me/theorems/c988dfb8-bced-5a63-b9d2-585356f1ea33
-- title:
--   Nondiagonalizable 2 x 2 matrices have a repeated eigenvalue
-- statement:
--   A 2 x 2 integer matrix that is not diagonalizable over C has a repeated eigenvalue.
-- source:
--   M. Afifurrahman and W. B. Wicaksono, Statistics of nondiagonalizable integer matrices, arXiv:2612.19925 (2026), Section 4

import Definitions.hex_ce.hex_13.Def_AfifurrahmanWicaksono2026_Defs
import Mathlib

namespace AfifurrahmanWicaksono2026

open Polynomial

theorem nondiag_imp_repeated (A : Matrix (Fin 2) (Fin 2) ℤ) :
    ¬ IsDiagonalizableC A → HasRepeatedEigenvalue A := by
  sorry

end AfifurrahmanWicaksono2026

-- Prove2me | Theorems.hex_94.hex_30.Thm_AfifurrahmanWicaksono2026_block_nondiag
-- name    : AfifurrahmanWicaksono2026.block_nondiag
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:20:18.558678+00:00
-- url     : https://prove2.me/theorems/9430a1bf-327a-5ae2-ae15-49bd9286dc7c
-- title:
--   The 2 x 2 block of Section 5 is not diagonalizable
-- statement:
--   If p q = r^2 and r > 0 then a I_2 + [[-r, p], [-q, r]] is not diagonalizable over C.
-- source:
--   M. Afifurrahman and W. B. Wicaksono, Statistics of nondiagonalizable integer matrices, arXiv:2612.19925 (2026), Section 5

import Definitions.hex_ce.hex_13.Def_AfifurrahmanWicaksono2026_Defs
import Mathlib

namespace AfifurrahmanWicaksono2026

open Polynomial

theorem block_nondiag (α p q r : ℤ) (hpq : p * q = r ^ 2) (hr : 0 < r) :
    ¬ IsDiagonalizableC (Matrix.scalar (Fin 2) α + !![-r, p; -q, r]) := by
  sorry

end AfifurrahmanWicaksono2026

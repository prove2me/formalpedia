-- Prove2me | Theorems.hex_ba.hex_7d.Thm_Liu2026_scalarOn_pscalar
-- name    : Liu2026.scalarOn_pscalar
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:07:28.651827+00:00
-- url     : https://prove2.me/theorems/ba7d0961-c4bc-57a8-a455-458d27c9a2c1
-- title:
--   Q^H A Q = lambda I implies P A P = lambda P for P = Q Q^H
-- statement:
--   A real scalar compression on a frame Q gives P A P = lambda P for P = Q Q^H.
-- source:
--   B. Liu, Rank-two scalar compressions and the dimension threshold for a correctable qubit, arXiv:2612.14414 (2026), Section 3, after equation (3)

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib

namespace Liu2026

open Matrix

theorem scalarOn_pscalar (n : ℕ) (Q : Matrix (Fin n) (Fin 2) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (h : ScalarOn Q A) : PScalar (Q * Qᴴ) A := by
  sorry

end Liu2026

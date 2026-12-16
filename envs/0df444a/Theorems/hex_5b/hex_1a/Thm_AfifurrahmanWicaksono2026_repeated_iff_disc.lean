-- Prove2me | Theorems.hex_5b.hex_1a.Thm_AfifurrahmanWicaksono2026_repeated_iff_disc
-- name    : AfifurrahmanWicaksono2026.repeated_iff_disc
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:16:31.399095+00:00
-- url     : https://prove2.me/theorems/5b1ae488-587f-5718-b16d-d92f5dc4640a
-- title:
--   A 2 x 2 integer matrix has a repeated eigenvalue iff its discriminant vanishes
-- statement:
--   For A = [[a, b], [c, d]] in M_2(Z): A has a repeated eigenvalue iff (a - d)^2 + 4bc = 0.
-- source:
--   M. Afifurrahman and W. B. Wicaksono, Statistics of nondiagonalizable integer matrices, arXiv:2612.19925 (2026), Section 4

import Definitions.hex_ce.hex_13.Def_AfifurrahmanWicaksono2026_Defs
import Mathlib

namespace AfifurrahmanWicaksono2026

open Polynomial

theorem repeated_iff_disc (A : Matrix (Fin 2) (Fin 2) ℤ) :
    HasRepeatedEigenvalue A ↔ (A 0 0 - A 1 1) ^ 2 + 4 * A 0 1 * A 1 0 = 0 := by
  sorry

end AfifurrahmanWicaksono2026

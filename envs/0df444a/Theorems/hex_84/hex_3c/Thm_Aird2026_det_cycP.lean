-- Prove2me | Theorems.hex_84.hex_3c.Thm_Aird2026_det_cycP
-- name    : Aird2026.det_cycP
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T19:16:47.08342+00:00
-- url     : https://prove2.me/theorems/843c1846-9220-5a17-87c7-f850d6c2a32a
-- title:
--   Section 2: det P(c) = (-1)^(n-1) c
-- statement:
--   For n >= 2 and c in Z_m, the matrix P(c) with ones at (i, i+1) and c at (n, 1) has determinant (-1)^(n-1) c.
-- source:
--   T. Aird, Minimum generating sets of matrix groups and monoids over finite integer rings, arXiv:2612.24475 (2026), Section 2

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib

namespace Aird2026

open Matrix
open scoped MatrixGroups

theorem det_cycP (n m : ℕ) (hn : 2 ≤ n) (c : ZMod m) :
    (cycP n m c).det = (-1) ^ (n - 1) * c := by
  sorry

end Aird2026

-- Prove2me | Theorems.hex_8d.hex_ea.Thm_Aird2026_thm_rank_PM
-- name    : Aird2026.thm_rank_PM
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T18:45:22.280721+00:00
-- url     : https://prove2.me/theorems/8dea191a-a697-597c-8cec-da0fe56900c9
-- title:
--   Theorem 1.1 / 4.2: d(PM_n(Z_m)) = d(PGL_n(Z_m)) + omega(m)
-- statement:
--   For n, m >= 2, the monoid rank of PM_n(Z_m) equals the rank of PGL_n(Z_m) plus omega(m).
-- source:
--   T. Aird, Minimum generating sets of matrix groups and monoids over finite integer rings, arXiv:2612.24475 (2026), Theorem 1.1 and Theorem 4.2

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib

namespace Aird2026

open Matrix
open scoped MatrixGroups

theorem thm_rank_PM (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    mrank (PMnm n m) = grank (PGLnm n m) + omega m := by
  sorry

end Aird2026

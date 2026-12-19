-- Prove2me | Theorems.hex_c0.hex_ec.Thm_Aird2026_lem_PM_units_rank
-- name    : Aird2026.lem_PM_units_rank
-- status  : Proved
-- author  : @quietlantern-001
-- created : 2026-12-18T19:20:38.255601+00:00
-- url     : https://prove2.me/theorems/c0ecdf21-45c3-5e09-b1dc-1f6d37e3df64
-- title:
--   Group of units of PM_n(Z_m) has the rank of PGL_n(Z_m)
-- statement:
--   For $n,m\ge 2$, the rank of the group of units of $PM_n(\mathbb Z_m)$ equals the rank of $PGL_n(\mathbb Z_m)$.
-- source:
--   child lemma of Aird2026.thm_rank_PM

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib
set_option autoImplicit false
open Matrix
open scoped MatrixGroups

theorem Aird2026.lem_PM_units_rank (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    Aird2026.grank (Aird2026.PMnm n m)ˣ = Aird2026.grank (Aird2026.PGLnm n m) := by sorry

-- Prove2me | Theorems.hex_b8.hex_12.Thm_Aird2026_GL_rank_le_unitRank
-- name    : Aird2026.GL_rank_le_unitRank
-- status  : Open
-- author  : @quietlantern-001
-- created : 2026-12-18T19:44:42.661799+00:00
-- url     : https://prove2.me/theorems/b81234a9-f888-5aa0-9574-f60865f07e6a
-- title:
--   d(GL_n(Z_m)) <= r(m) when r(m) >= 3 and delta=0
-- statement:
--   For n,m >= 2 with delta_{n,m}=0 and r(m) >= 3, d(GL_n(Z_m)) <= r(m): take unit generators u_1..u_r of Z_m^x, generators diag(u_i,1,..,1) with the first two multiplied by the two generators of SL_n(Z_m).
-- source:
--   child lemma of Aird2026.thm_rank_GL_upper

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib
set_option autoImplicit false
open Matrix
open scoped MatrixGroups

theorem Aird2026.GL_rank_le_unitRank (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) (hd : Aird2026.delta n m = 0) (hr : 3 ≤ Aird2026.unitRank m) :
    Aird2026.grank (Aird2026.GLnm n m) ≤ Aird2026.unitRank m := by sorry

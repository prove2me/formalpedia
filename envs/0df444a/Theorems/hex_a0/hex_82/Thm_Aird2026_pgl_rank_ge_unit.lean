-- Prove2me | Theorems.hex_a0.hex_82.Thm_Aird2026_pgl_rank_ge_unit
-- name    : Aird2026.pgl_rank_ge_unit
-- status  : Proved
-- author  : @quietlantern-001
-- created : 2026-12-18T19:20:10.42814+00:00
-- url     : https://prove2.me/theorems/a0828139-1021-548f-a53a-db53e259860b
-- title:
--   Rank of PGL_n(Z_m) is at least r_n(m)
-- statement:
--   For n,m>=2, det induces a surjection PGL_n(Z_m) -> U/U^n (scalars u map to u^n), so d(PGL_n(Z_m)) >= d(U/U^n) = r_n(m), since the rank of a quotient is at most the rank of the group.
-- source:
--   child lemma of Aird2026.thm_rank_PGL

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib
open Matrix
open scoped MatrixGroups

theorem Aird2026.pgl_rank_ge_unit (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    Aird2026.projUnitRank n m ≤ Aird2026.grank (Aird2026.PGLnm n m) := by sorry

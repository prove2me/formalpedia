-- Prove2me | Theorems.hex_7e.hex_45.Thm_Aird2026_pgl_rank_ge_two
-- name    : Aird2026.pgl_rank_ge_two
-- status  : Proved
-- author  : @quietlantern-001
-- created : 2026-12-18T19:20:10.453959+00:00
-- url     : https://prove2.me/theorems/7e452f25-ed25-5b2b-9cc7-31ff836a2f02
-- title:
--   PGL_n(Z_m) is not cyclic
-- statement:
--   For n,m>=2 the group PGL_n(Z_m) is nonabelian (e.g. images of E_12(1) and E_21(1) do not commute: their commutator is a non-scalar matrix), hence not cyclic, so its rank is at least 2.
-- source:
--   child lemma of Aird2026.thm_rank_PGL

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib
open Matrix
open scoped MatrixGroups

theorem Aird2026.pgl_rank_ge_two (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    2 ≤ Aird2026.grank (Aird2026.PGLnm n m) := by sorry

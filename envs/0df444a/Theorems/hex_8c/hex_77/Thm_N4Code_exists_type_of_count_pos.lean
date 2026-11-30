-- Prove2me | Theorems.hex_8c.hex_77.Thm_N4Code_exists_type_of_count_pos
-- name    : N4Code.exists_type_of_count_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:22:06.391495+00:00
-- url     : https://prove2.me/theorems/8c775a5b-9de7-442f-8edf-d96dea6a6323
-- title:
--   N4 Code: exists type of count pos
-- statement:
--   A position with positive type count.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8414-L8417
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8414-L8417

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.exists_type_of_count_pos {n : ℕ} {C : Code n} {i : ℕ} (h : 0 < count C i) :
    ∃ t : Fin n, colVal (C t) = i := by sorry

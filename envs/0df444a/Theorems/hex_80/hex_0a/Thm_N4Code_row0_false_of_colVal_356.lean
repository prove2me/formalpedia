-- Prove2me | Theorems.hex_80.hex_0a.Thm_N4Code_row0_false_of_colVal_356
-- name    : N4Code.row0_false_of_colVal_356
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:07:39.201983+00:00
-- url     : https://prove2.me/theorems/800adb43-beda-4f5a-a3bf-542c6233f1cd
-- title:
--   N4 Code: row0 false of col Val 356
-- statement:
--   A type-3/5/6 column has its row-1 bit (index 0) false.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8347-L8352
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8347-L8352

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.row0_false_of_colVal_356 {c : Column} (h : colVal c = 3 ∨ colVal c = 5 ∨ colVal c = 6) :
    c 0 = false := by sorry

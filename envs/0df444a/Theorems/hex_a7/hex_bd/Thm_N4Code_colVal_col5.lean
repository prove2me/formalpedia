-- Prove2me | Theorems.hex_a7.hex_bd.Thm_N4Code_colVal_col5
-- name    : N4Code.colVal_col5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:58:59.574845+00:00
-- url     : https://prove2.me/theorems/a7bdd915-9005-56c4-9708-6943c687b770
-- title:
--   N4 Code: col Val col5
-- statement:
--   `colVal col5 = 5`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L37-L37
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L37-L37

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.colVal_col5 : colVal col5 = 5 := by sorry

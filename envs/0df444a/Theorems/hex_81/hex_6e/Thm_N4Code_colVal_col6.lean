-- Prove2me | Theorems.hex_81.hex_6e.Thm_N4Code_colVal_col6
-- name    : N4Code.colVal_col6
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:59:02.321975+00:00
-- url     : https://prove2.me/theorems/816e0ae1-685e-5ae9-b602-02d76879b309
-- title:
--   N4 Code: col Val col6
-- statement:
--   `colVal col6 = 6`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L41-L41
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L41-L41

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.colVal_col6 : colVal col6 = 6 := by sorry

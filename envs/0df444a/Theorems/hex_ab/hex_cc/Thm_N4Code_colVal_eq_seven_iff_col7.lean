-- Prove2me | Theorems.hex_ab.hex_cc.Thm_N4Code_colVal_eq_seven_iff_col7
-- name    : N4Code.colVal_eq_seven_iff_col7
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:46.879402+00:00
-- url     : https://prove2.me/theorems/abcc9d7f-3410-5d5c-87a3-8f7e84505bf8
-- title:
--   N4 Code: col Val eq seven iff col7
-- statement:
--   colVal c = 7 iff c is the type-7 column.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L600-L601
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L600-L601

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.colVal_eq_seven_iff_col7 (c : Column) : colVal c = 7 ↔ c = col7 := by sorry

-- Prove2me | Theorems.hex_70.hex_88.Thm_N4Code_colVal_swapRows01Code
-- name    : N4Code.colVal_swapRows01Code
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:01:34.625919+00:00
-- url     : https://prove2.me/theorems/708883a3-4ac3-4232-8e09-6f0321f0f569
-- title:
--   N4 Code: col Val swap Rows01 Code
-- statement:
--   The type number of a column of `swapRows01Code` is `swapVal01` of the
--   original type number (for a Columns07 code).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1700-L1705
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1700-L1705

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.colVal_swapRows01Code {n : ℕ} (C : Code n) (h07 : Columns07 C) (u : Fin n) :
    colVal (swapRows01Code C u) = swapVal01 (colVal (C u)) := by sorry

-- Prove2me | Theorems.hex_4b.hex_6b.Thm_N4Code_swapRows01Code_col1
-- name    : N4Code.swapRows01Code_col1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:04:04.963564+00:00
-- url     : https://prove2.me/theorems/4b6b929d-0e96-55d5-88a7-2a9e312967e8
-- title:
--   N4 Code: swap Rows01 Code col1
-- statement:
--   A type-1 column is fixed by the swap-and-flip equivalence.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1730-L1736
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1730-L1736

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.swapRows01Code_col1 {n : ℕ} (C : Code n) (h07 : Columns07 C) (t : Fin n)
    (hcol : C t = col1) : swapRows01Code C t = col1 := by sorry

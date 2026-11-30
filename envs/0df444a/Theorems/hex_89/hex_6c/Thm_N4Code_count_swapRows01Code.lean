-- Prove2me | Theorems.hex_89.hex_6c.Thm_N4Code_count_swapRows01Code
-- name    : N4Code.count_swapRows01Code
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:59:59.635398+00:00
-- url     : https://prove2.me/theorems/896c0dcb-bcec-46d6-baea-f7f4be354154
-- title:
--   N4 Code: count swap Rows01 Code
-- statement:
--   Counts of `swapRows01Code` are the `swapVal01`-relabelled counts of C.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1739-L1742
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1739-L1742

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.count_swapRows01Code {n : ℕ} (C : Code n) (h07 : Columns07 C) (i : ℕ) :
    count (swapRows01Code C) i = count C (swapVal01 i) := by sorry

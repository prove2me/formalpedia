-- Prove2me | Theorems.hex_c1.hex_cd.Thm_N4Code_totalCounts_swapRows01Code_1356
-- name    : N4Code.totalCounts_swapRows01Code_1356
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:04:45.941624+00:00
-- url     : https://prove2.me/theorems/c1cd43c4-7ff3-4ff4-acd2-2504b864ec4d
-- title:
--   N4 Code: total Counts swap Rows01 Code 1356
-- statement:
--   `swapRows01Code` preserves `totalCounts` over {1,3,5,6}.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2878-L2885
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2878-L2885

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.totalCounts_swapRows01Code_1356 {n : ℕ} (C : Code n) (h07 : Columns07 C)
    (h : totalCounts C {1,3,5,6} = n) :
    totalCounts (swapRows01Code C) {1,3,5,6} = n := by sorry

-- Prove2me | Theorems.hex_69.hex_4b.Thm_N4Code_totalCounts_3456_of_16
-- name    : N4Code.totalCounts_3456_of_16
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:12:28.300679+00:00
-- url     : https://prove2.me/theorems/694bd6ee-0360-5f9d-a7de-d79df954d6ea
-- title:
--   N4 Code: total Counts 3456 of 16
-- statement:
--   `totalCounts` restricted to {3,4,5,6} equals n when |1|=|2|=0.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2680-L2684
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2680-L2684

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.totalCounts_3456_of_16 {n : ℕ} (C : Code n) (h : totalCounts C {1,2,3,4,5,6} = n)
    (hc1 : count C 1 = 0) (hc2 : count C 2 = 0) :
    totalCounts C {3,4,5,6} = n := by sorry

-- Prove2me | Theorems.hex_a4.hex_11.Thm_N4Code_totalCounts_356_of_1356
-- name    : N4Code.totalCounts_356_of_1356
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:28:10.68626+00:00
-- url     : https://prove2.me/theorems/a4112cd7-1206-44b5-84a6-37e75004052a
-- title:
--   N4 Code: total Counts 356 of 1356
-- statement:
--   `totalCounts` over {3,5,6} when there are no type-1 columns.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2990-L2994
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2990-L2994

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.totalCounts_356_of_1356 {n : ℕ} (C : Code n)
    (h : totalCounts C {1,3,5,6} = n) (h1 : count C 1 = 0) :
    totalCounts C {3,5,6} = n := by sorry

-- Prove2me | Theorems.hex_bc.hex_44.Thm_N4Code_totalCounts_1356_of_mem
-- name    : N4Code.totalCounts_1356_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:16:29.754856+00:00
-- url     : https://prove2.me/theorems/bc4420e5-0835-481c-ab1f-4f89983c77a7
-- title:
--   N4 Code: total Counts 1356 of mem
-- statement:
--   A code whose columns all have types in {1,3,5,6} has totalCounts
--   {1,3,5,6} = n.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L5341-L5356
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L5341-L5356

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.totalCounts_1356_of_mem {n : ℕ} (C : Code n)
    (htypes : ∀ t : Fin n, colVal (C t) = 1 ∨ colVal (C t) = 3 ∨ colVal (C t) = 5 ∨ colVal (C t) = 6) :
    totalCounts C {1,3,5,6} = n := by sorry

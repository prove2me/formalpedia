-- Prove2me | Theorems.hex_8b.hex_18.Thm_N4Code_count_247_zero_of_1356
-- name    : N4Code.count_247_zero_of_1356
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:05:20.929973+00:00
-- url     : https://prove2.me/theorems/8b182c8a-2e58-4cc4-acb7-2149ab3ef0a0
-- title:
--   N4 Code: count 247 zero of 1356
-- statement:
--   A {1,3,5,6}-code has no type-2, type-4, or type-7 columns.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4368-L4401
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4368-L4401

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.count_247_zero_of_1356 {n : ℕ} (C : Code n) (h : totalCounts C {1,3,5,6} = n) :
    count C 2 = 0 ∧ count C 4 = 0 ∧ count C 7 = 0 := by sorry

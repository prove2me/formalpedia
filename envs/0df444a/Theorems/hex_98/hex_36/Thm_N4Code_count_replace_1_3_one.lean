-- Prove2me | Theorems.hex_98.hex_36.Thm_N4Code_count_replace_1_3_one
-- name    : N4Code.count_replace_1_3_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:39.653454+00:00
-- url     : https://prove2.me/theorems/9836da81-99b2-4a3f-a79f-7450c64640f0
-- title:
--   N4 Code: count replace 1 3 one
-- statement:
--   Replacing a type-1 column by type 3 lowers |1| by one.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L554-L556
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L554-L556

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.count_replace_1_3_one {n : ℕ} (C : Code n) (t : Fin n) (ht : C t = col1) :
    count (replaceColumn C t col3) 1 = count C 1 - 1 := by sorry

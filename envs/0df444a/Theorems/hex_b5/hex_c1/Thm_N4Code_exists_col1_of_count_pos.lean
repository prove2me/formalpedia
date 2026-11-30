-- Prove2me | Theorems.hex_b5.hex_c1.Thm_N4Code_exists_col1_of_count_pos
-- name    : N4Code.exists_col1_of_count_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:21.512943+00:00
-- url     : https://prove2.me/theorems/b5c1d868-5b4b-4fe7-8d2d-afdab1a180d9
-- title:
--   N4 Code: exists col1 of count pos
-- statement:
--   A positive |1| count gives a type-1 column.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L434-L437
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L434-L437

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.exists_col1_of_count_pos {n : ℕ} (C : Code n) (h : 1 ≤ count C 1) :
    ∃ t : Fin n, C t = col1 := by sorry

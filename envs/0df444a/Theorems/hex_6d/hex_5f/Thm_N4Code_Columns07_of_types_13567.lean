-- Prove2me | Theorems.hex_6d.hex_5f.Thm_N4Code_Columns07_of_types_13567
-- name    : N4Code.Columns07_of_types_13567
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:09:29.638027+00:00
-- url     : https://prove2.me/theorems/6d5f6135-2618-424c-963e-6418b3cc3e4d
-- title:
--   N4 Code: Columns07 of types 13567
-- statement:
--   Columns of a {1,3,5,6,7}-code have row 0 clear.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L611-L631
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L611-L631

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.Columns07_of_types_13567 {n : ℕ} (C : Code n)
    (h : totalCounts C {1, 3, 5, 6, 7} = n) : Columns07 C := by sorry

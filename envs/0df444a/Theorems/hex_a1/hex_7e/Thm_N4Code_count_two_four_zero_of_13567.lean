-- Prove2me | Theorems.hex_a1.hex_7e.Thm_N4Code_count_two_four_zero_of_13567
-- name    : N4Code.count_two_four_zero_of_13567
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:09:45.387176+00:00
-- url     : https://prove2.me/theorems/a17ef519-3d17-5457-9fb4-531d910676d1
-- title:
--   N4 Code: count two four zero of 13567
-- statement:
--   A {1,3,5,6,7}-code has no type-2 or type-4 columns.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L634-L669
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L634-L669

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.count_two_four_zero_of_13567 {n : ℕ} (C : Code n)
    (h : totalCounts C {1, 3, 5, 6, 7} = n) :
    count C 2 = 0 ∧ count C 4 = 0 := by sorry

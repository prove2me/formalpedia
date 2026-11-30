-- Prove2me | Theorems.hex_69.hex_04.Thm_N4Code_hammingDist_row2_row3_swapRows02
-- name    : N4Code.hammingDist_row2_row3_swapRows02
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:26.383352+00:00
-- url     : https://prove2.me/theorems/6904b4e4-ba44-5db1-9803-bbd478454fb6
-- title:
--   N4 Code: hamming Dist row2 row3 swap Rows02
-- statement:
--   w(c₃⊕c₄) of the swapped code is w(c₁⊕c₄) of C.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2970-L2977
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2970-L2977

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.hammingDist_row2_row3_swapRows02 {n : ℕ} (C : Code n) :
    hammingDist (row2 (swapRows02Code C)) (row3 (swapRows02Code C)) =
      hammingDist (row0 C) (row3 C) := by sorry

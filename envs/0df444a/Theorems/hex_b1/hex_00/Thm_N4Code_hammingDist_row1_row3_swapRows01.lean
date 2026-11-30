-- Prove2me | Theorems.hex_b1.hex_00.Thm_N4Code_hammingDist_row1_row3_swapRows01
-- name    : N4Code.hammingDist_row1_row3_swapRows01
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:19.224669+00:00
-- url     : https://prove2.me/theorems/b100ba74-9cfd-59bb-97d4-3c9baba1bd48
-- title:
--   N4 Code: hamming Dist row1 row3 swap Rows01
-- statement:
--   w(c₂⊕c₄) of the swapped code is w(c₁⊕c₄) of C.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2868-L2875
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2868-L2875

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.hammingDist_row1_row3_swapRows01 {n : ℕ} (C : Code n) :
    hammingDist (row1 (swapRows01Code C)) (row3 (swapRows01Code C)) =
      hammingDist (row0 C) (row3 C) := by sorry

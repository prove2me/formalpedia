-- Prove2me | Theorems.hex_53.hex_60.Thm_N4Code_hammingDist_row1_row3_eq
-- name    : N4Code.hammingDist_row1_row3_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:11:25.35977+00:00
-- url     : https://prove2.me/theorems/53605d52-05e3-4d4f-b387-7c0bb7aa15b6
-- title:
--   N4 Code: hamming Dist row1 row3 eq
-- statement:
--   w(c₂ ⊕ c₄) = |1|+|3|+|4|+|6| for a Columns07 code.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2142-L2166
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2142-L2166

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.hammingDist_row1_row3_eq {n : ℕ} (C : Code n) (h07 : Columns07 C) :
    hammingDist (row1 C) (row3 C) = count C 1 + count C 3 + count C 4 + count C 6 := by sorry

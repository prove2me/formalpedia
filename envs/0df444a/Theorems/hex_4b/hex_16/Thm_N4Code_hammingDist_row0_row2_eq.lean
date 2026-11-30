-- Prove2me | Theorems.hex_4b.hex_16.Thm_N4Code_hammingDist_row0_row2_eq
-- name    : N4Code.hammingDist_row0_row2_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:46.211574+00:00
-- url     : https://prove2.me/theorems/4b161d40-4f03-44a5-a18f-77d2eda24f57
-- title:
--   N4 Code: hamming Dist row0 row2 eq
-- statement:
--   w(c₁ ⊕ c₃) = |2|+|3|+|6|+|7| for a Columns07 code (paper eq. w2).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L722-L746
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L722-L746

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.hammingDist_row0_row2_eq {n : ℕ} (C : Code n) (h07 : Columns07 C) :
    hammingDist (row0 C) (row2 C) = count C 2 + count C 3 + count C 6 + count C 7 := by sorry

-- Prove2me | Theorems.hex_d2.hex_99.Thm_N4Code_hammingDist_row1_row2_of_types1356
-- name    : N4Code.hammingDist_row1_row2_of_types1356
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:33.672958+00:00
-- url     : https://prove2.me/theorems/d2992aa7-309a-5a42-abf4-52f7495b64fd
-- title:
--   N4 Code: hamming Dist row1 row2 of types1356
-- statement:
--   w(c₂⊕c₃) = |3|+|5| for a code with only types 1,3,5,6.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L530-L550
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L530-L550

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.hammingDist_row1_row2_of_types1356 {n : ℕ} (C : Code n)
    (h : ∀ t : Fin n, colVal (C t) = 1 ∨ colVal (C t) = 3 ∨ colVal (C t) = 5 ∨ colVal (C t) = 6) :
    hammingDist (row1 C) (row2 C) = count C 3 + count C 5 := by sorry

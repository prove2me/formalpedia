-- Prove2me | Theorems.hex_7a.hex_34.Thm_N4Code_exists_col_of_colVal
-- name    : N4Code.exists_col_of_colVal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:03.800828+00:00
-- url     : https://prove2.me/theorems/7a34fcb7-b2b0-5aa8-817c-04be5da1a254
-- title:
--   N4 Code: exists col of col Val
-- statement:
--   A positive |i| count gives a column of type i.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2190-L2195
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2190-L2195

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.exists_col_of_colVal {n : ℕ} (C : Code n) (i : ℕ) (h : 1 ≤ count C i) :
    ∃ t : Fin n, colVal (C t) = i := by sorry

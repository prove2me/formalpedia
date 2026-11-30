-- Prove2me | Theorems.hex_78.hex_d0.Thm_N4Code_row_rowPermutedCode
-- name    : N4Code.row_rowPermutedCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:01:53.292552+00:00
-- url     : https://prove2.me/theorems/78d05847-4a6a-4c86-a44a-7f66b5be8cb1
-- title:
--   N4 Code: row row Permuted Code
-- statement:
--   Rows of a row-permuted code are the permuted rows of the original code.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2215-L2218
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2215-L2218

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.row_rowPermutedCode {n : ℕ} (ρ : Equiv (Fin 4) (Fin 4)) (C : Code n) (j : Fin 4) :
    row (rowPermutedCode ρ C) j = row C (ρ j) := by sorry

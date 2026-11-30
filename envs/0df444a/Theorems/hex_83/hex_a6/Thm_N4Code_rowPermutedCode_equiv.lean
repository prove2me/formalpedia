-- Prove2me | Theorems.hex_83.hex_a6.Thm_N4Code_rowPermutedCode_equiv
-- name    : N4Code.rowPermutedCode_equiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:10.320673+00:00
-- url     : https://prove2.me/theorems/83a66ab1-787a-4ca9-bead-0413fed346ac
-- title:
--   N4 Code: row Permuted Code equiv
-- statement:
--   `rowPermutedCode` is an equivalence.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2208-L2212
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2208-L2212

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.rowPermutedCode_equiv {n : ℕ} (ρ : Equiv (Fin 4) (Fin 4)) (C : Code n) :
    Equivalent C (rowPermutedCode ρ C) := by sorry

-- Prove2me | Theorems.hex_7d.hex_62.Thm_N4Code_count_rowPermutedCode_of_1357
-- name    : N4Code.count_rowPermutedCode_of_1357
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:16:31.658679+00:00
-- url     : https://prove2.me/theorems/7d620cc6-c772-40b0-bbca-47a36b660b3a
-- title:
--   N4 Code: count row Permuted Code of 1357
-- statement:
--   Count transport for a row permutation mapping {1,3,5,7} types by a known
--   rule.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L5360-L5374
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L5360-L5374

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.count_rowPermutedCode_of_1357 {n : ℕ} (ρ : Equiv (Fin 4) (Fin 4)) (C : Code n) (i j : ℕ)
    (hS : ∀ t : Fin n, colVal (C t) ∈ ({1,3,5,7} : Finset ℕ))
    (h : ∀ v ∈ ({1,3,5,7} : Finset ℕ), colVal (rowPermute ρ (colOfNat v)) = i ↔ v = j) :
    count (rowPermutedCode ρ C) i = count C j := by sorry

-- Prove2me | Theorems.hex_57.hex_ac.Thm_N4Code_count_rowPermutedCode_of_set
-- name    : N4Code.count_rowPermutedCode_of_set
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:47.975497+00:00
-- url     : https://prove2.me/theorems/57ac54e4-f631-4b86-add0-95713bb1f665
-- title:
--   N4 Code: count row Permuted Code of set
-- statement:
--   The N4 Code construction uses the count row Permuted Code of set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3540-L3555
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3540-L3555

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.count_rowPermutedCode_of_set {n : ℕ} (ρ : Equiv (Fin 4) (Fin 4)) (C : Code n)
    (S : Finset ℕ) (i j : ℕ)
    (hS : ∀ t : Fin n, colVal (C t) ∈ S)
    (hmap : ∀ v ∈ S, colVal (rowPermute ρ (colOfNat v)) = i ↔ v = j) :
    count (rowPermutedCode ρ C) i = count C j := by sorry

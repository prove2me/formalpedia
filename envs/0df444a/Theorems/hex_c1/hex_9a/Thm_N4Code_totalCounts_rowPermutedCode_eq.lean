-- Prove2me | Theorems.hex_c1.hex_9a.Thm_N4Code_totalCounts_rowPermutedCode_eq
-- name    : N4Code.totalCounts_rowPermutedCode_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:04:32.398752+00:00
-- url     : https://prove2.me/theorems/c19acacd-e430-5d95-992b-1468ac14c204
-- title:
--   N4 Code: total Counts row Permuted Code eq
-- statement:
--   `totalCounts` over a permuted type set is preserved by a row permutation.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2577-L2588
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2577-L2588

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.totalCounts_rowPermutedCode_eq {n : ℕ} (ρ : Equiv (Fin 4) (Fin 4)) (C : Code n) (S : Finset ℕ)
    (hS : ∀ t : Fin n, colVal (C t) ∈ S)
    (hperm : ∀ v ∈ S, colVal (rowPermute ρ (colOfNat v)) ∈ S) :
    totalCounts (rowPermutedCode ρ C) S = totalCounts C S := by sorry

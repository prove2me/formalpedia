-- Prove2me | Theorems.hex_88.hex_78.Thm_density_WB
-- name    : density_WB
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T10:10:22.816408+00:00
-- url     : https://prove2.me/theorems/88789dfc-5dc5-445f-b8f9-c27a0941b3f3
-- title:
--   density WB: density WB
-- statement:
--   The density WB construction uses the density WB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YaelDillies/forbidden-matrix/blob/b2687f196ca1542408cd2d2460013f084bfda3df/ForbiddenMatrix/PermutationPatterns.lean#L369-L484
-- source:
--   https://github.com/YaelDillies/forbidden-matrix/blob/b2687f196ca1542408cd2d2460013f084bfda3df/ForbiddenMatrix/PermutationPatterns.lean#L369-L484

module
public import Definitions.hex_2d.hex_1a.Def_ForbiddenMatrix_SmallPatterns
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Nat.Choose.Basic
public import Definitions.hex_90.hex_42.Def_ForbiddenMatrix_Mathlib_Data_ZMod_Basic
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Qify
public import Definitions.hex_01.hex_f6.Def_ForbiddenMatrix_PermutationPatterns
set_option autoImplicit true
@[expose] public section
public section
open Finset Set OrderDual Equiv
variable {k n q : ℕ}

theorem density_WB {n k : ℕ} (h_n : 0 < n) (h_k : k ^ 2 ∣ n) (M : Fin n → Fin n → Prop)
     {σ : Perm (Fin k)} (M_avoid_perm : ¬ Contains (PermPattern σ) M) :
    let q := k ^ 2
    let B := blkMatrix M q
    let W (i j : Fin (n / q)) : Prop := k ≤ #{c | ∃ r, (r, c) ∈ rectPtsetqMatrix M q i j}
    let WB : Fin (n / q) → Fin (n / q) → Prop := fun i j ↦ W i j ∧ B i j
    density WB ≤ n / k ^ 2 * (k * (k ^ 2).choose k) := by sorry

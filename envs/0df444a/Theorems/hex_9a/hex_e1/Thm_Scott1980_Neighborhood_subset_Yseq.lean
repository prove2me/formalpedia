-- Prove2me | Theorems.hex_9a.hex_e1.Thm_Scott1980_Neighborhood_subset_Yseq
-- name    : Scott1980.Neighborhood.subset_Yseq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:35:34.380864+00:00
-- url     : https://prove2.me/theorems/9ae1d210-0e9e-5847-8e98-6a07afdc6b5c
-- title:
--   Neighborhood: subset Yseq
-- statement:
--   The Neighborhood construction uses the subset Yseq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L387-L389
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L387-L389

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Mathlib.Data.Fintype.Pi
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}
variable (split : Set α → Set ℚ → Set α → Set ℚ × Set ℚ)
variable (X : ℕ → Set α) (Δ : Set α)
variable (hΔ : Δ.Nonempty) (hsplit : SplitSpec split)
include hΔ hsplit
omit hΔ hsplit

theorem Scott1980.Neighborhood.subset_Yseq {n : ℕ} (δ' : Fin n → Bool) :
    atomU split X Δ (extendTrue δ') (n + 1) ⊆ Yseq split X Δ n := by sorry

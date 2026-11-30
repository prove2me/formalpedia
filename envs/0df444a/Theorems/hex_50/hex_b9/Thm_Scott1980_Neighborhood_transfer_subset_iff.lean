-- Prove2me | Theorems.hex_50.hex_b9.Thm_Scott1980_Neighborhood_transfer_subset_iff
-- name    : Scott1980.Neighborhood.transfer_subset_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:36:05.863132+00:00
-- url     : https://prove2.me/theorems/50b941f8-916b-586a-b690-f8d79c256260
-- title:
--   Neighborhood: transfer subset iff
-- statement:
--   Subset transfer: `X i ⊆ X j` (restricted to the carrier `Δ`) iff `Y i ⊆ Y j` (restricted to
--   `U.master`). Obtained from `transfer_empty_iff` applied to the two-point constraint list
--   witnessing `x ∈ X i \ X j`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L548-L570
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L548-L570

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

theorem Scott1980.Neighborhood.transfer_subset_iff (i j : ℕ) :
    Δ ∩ X i ⊆ X j ↔ U.master ∩ Yseq split X Δ i ⊆ Yseq split X Δ j := by sorry

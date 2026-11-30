-- Prove2me | Theorems.hex_7b.hex_e8.Thm_Scott1980_Neighborhood_transfer_inter_eq_iff
-- name    : Scott1980.Neighborhood.transfer_inter_eq_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:36:16.903665+00:00
-- url     : https://prove2.me/theorems/7be87774-f32a-54c8-9a99-7fd65dec96b3
-- title:
--   Neighborhood: transfer inter eq iff
-- statement:
--   **Equation transfer.** If `X k = X i ∩ X j` on `D`'s side (with all three sets `⊆ Δ`, as holds
--   automatically whenever they are genuine `D`-neighbourhoods), then `Y k = Y i ∩ Y j` on `U`'s side,
--   and conversely. This is assembled from `transfer_subset_iff` (twice, for `Xk ⊆ Xi`/`Xk ⊆ Xj`) and
--   `transfer_double_subset_iff` (once, for `Xi ∩ Xj ⊆ Xk`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L665-L689
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L665-L689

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

theorem Scott1980.Neighborhood.transfer_inter_eq_iff (i j k : ℕ) (hi : X i ⊆ Δ) (_hj : X j ⊆ Δ) (hk : X k ⊆ Δ) :
    X i ∩ X j = X k ↔ Yseq split X Δ i ∩ Yseq split X Δ j = Yseq split X Δ k := by sorry

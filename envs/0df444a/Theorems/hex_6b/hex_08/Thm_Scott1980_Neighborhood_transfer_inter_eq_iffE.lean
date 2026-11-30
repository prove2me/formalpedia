-- Prove2me | Theorems.hex_6b.hex_08.Thm_Scott1980_Neighborhood_transfer_inter_eq_iffE
-- name    : Scott1980.Neighborhood.transfer_inter_eq_iffE
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:50:56.819669+00:00
-- url     : https://prove2.me/theorems/6b086f63-22ee-5289-a219-5a9bce1138c5
-- title:
--   Neighborhood: transfer inter eq iff E
-- statement:
--   **Equation transfer, generalized to `E`.** If `X k = X i ∩ X j` on `D`'s side (with all three
--   sets `⊆ Δ`), then `YseqE k = YseqE i ∩ YseqE j` on `E`'s side, and conversely. Mirrors
--   `transfer_inter_eq_iff`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812cYseq.lean#L400-L426
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812cYseq.lean#L400-L426

import Definitions.hex_30.hex_7a.Def_Scott1980_Neighborhood_Exercise812c
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Definitions.hex_fa.hex_43.Def_Scott1980_Neighborhood_Exercise812cYseq
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α γ : Type*}
variable (E : NeighborhoodSystem γ) (split : Set α → Set γ → Set α → Set γ × Set γ)
variable (X : ℕ → Set α) (Δ : Set α)
variable (hΔ : Δ.Nonempty) (hEmne : E.master.Nonempty) (hsplit : SplitSpec' E split)
include hΔ hEmne hsplit

theorem Scott1980.Neighborhood.transfer_inter_eq_iffE (i j k : ℕ) (hi : X i ⊆ Δ) (_hj : X j ⊆ Δ) (hk : X k ⊆ Δ) :
    X i ∩ X j = X k ↔ YseqE E split X Δ i ∩ YseqE E split X Δ j = YseqE E split X Δ k := by sorry

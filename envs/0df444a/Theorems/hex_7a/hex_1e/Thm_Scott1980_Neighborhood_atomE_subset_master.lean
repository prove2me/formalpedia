-- Prove2me | Theorems.hex_7a.hex_1e.Thm_Scott1980_Neighborhood_atomE_subset_master
-- name    : Scott1980.Neighborhood.atomE_subset_master
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:24:40.637224+00:00
-- url     : https://prove2.me/theorems/7a1e1679-297c-52b2-bff0-2e939646b44e
-- title:
--   Neighborhood: atom E subset master
-- statement:
--   `atomE E split X Δ δ n` is always a subset of `E.master` (mirrors `atomU_subset_master`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812cYseq.lean#L236-L239
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812cYseq.lean#L236-L239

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

theorem Scott1980.Neighborhood.atomE_subset_master (δ : ℕ → Bool) (n : ℕ) : atomE E split X Δ δ n ⊆ E.master := by sorry

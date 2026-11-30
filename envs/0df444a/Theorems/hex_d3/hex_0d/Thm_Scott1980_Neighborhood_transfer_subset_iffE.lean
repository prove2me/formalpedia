-- Prove2me | Theorems.hex_d3.hex_0d.Thm_Scott1980_Neighborhood_transfer_subset_iffE
-- name    : Scott1980.Neighborhood.transfer_subset_iffE
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:14:45.538162+00:00
-- url     : https://prove2.me/theorems/d30dbe31-bc6c-5410-90c6-79952e111e53
-- title:
--   Neighborhood: transfer subset iff E
-- statement:
--   Subset transfer, generalized to `E`: `X i ⊆ X j` (restricted to `Δ`) iff `YseqE i ⊆ YseqE j`
--   (restricted to `E.master`). Mirrors `transfer_subset_iff`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812cYseq.lean#L311-L333
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812cYseq.lean#L311-L333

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

theorem Scott1980.Neighborhood.transfer_subset_iffE (i j : ℕ) :
    Δ ∩ X i ⊆ X j ↔ E.master ∩ YseqE E split X Δ i ⊆ YseqE E split X Δ j := by sorry

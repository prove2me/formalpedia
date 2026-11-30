-- Prove2me | Theorems.hex_9b.hex_7d.Thm_Scott1980_Neighborhood_Yseq_subset_master
-- name    : Scott1980.Neighborhood.Yseq_subset_master
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:35:59.228492+00:00
-- url     : https://prove2.me/theorems/9b7db775-3a3e-4eb7-8089-65c6fac7e645
-- title:
--   Neighborhood: Yseq subset master
-- statement:
--   `Yseq split X Δ n` is always a subset of `U.master`: it is a union of `atomU`-pieces at depth
--   `n+1`, each of which is `⊆ U.master` by `atomU_subset_master`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L632-L633
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L632-L633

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

theorem Scott1980.Neighborhood.Yseq_subset_master (n : ℕ) : Yseq split X Δ n ⊆ U.master := by sorry

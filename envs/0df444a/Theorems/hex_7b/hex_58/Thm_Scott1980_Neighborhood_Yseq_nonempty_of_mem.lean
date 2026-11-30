-- Prove2me | Theorems.hex_7b.hex_58.Thm_Scott1980_Neighborhood_Yseq_nonempty_of_mem
-- name    : Scott1980.Neighborhood.Yseq_nonempty_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:30:45.461744+00:00
-- url     : https://prove2.me/theorems/7b58b317-b9d7-4443-b2b8-050ff2005bca
-- title:
--   Neighborhood: Yseq nonempty of mem
-- statement:
--   If `x ∈ X n` (and `x ∈ Δ`, automatic whenever `X n ⊆ Δ`), then `Yseq split X Δ n` is
--   non-empty: the canonical sign sequence `δ₀ k := decide (x ∈ X k)` produces a depth-`n` atom
--   containing `x` (hence non-empty), which `X n` (since `x ∈ X n`) splits into a non-empty
--   `"+"`-piece that is, by `split_fst_eq_inter_Yseq`, a subset of `Yseq split X Δ n`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L705-L730
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L705-L730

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

theorem Scott1980.Neighborhood.Yseq_nonempty_of_mem {n : ℕ} {x : α} (hxΔ : x ∈ Δ) (hxn : x ∈ X n) :
    (Yseq split X Δ n).Nonempty := by sorry

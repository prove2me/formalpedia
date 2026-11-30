-- Prove2me | Theorems.hex_88.hex_33.Thm_Scott1980_Neighborhood_atomU_congr
-- name    : Scott1980.Neighborhood.atomU_congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:35:40.363996+00:00
-- url     : https://prove2.me/theorems/8833a84d-b387-45b1-a3a0-7ac44a519c4a
-- title:
--   Neighborhood: atom U congr
-- statement:
--   Extending/changing `δ` at or beyond position `n` does not change `atomU split X Δ δ n` (mirrors
--   `genAtom_congr`; needs no invariant, since `split` is an ordinary function of its inputs).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L260-L270
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L260-L270

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Mathlib.Data.Fintype.Pi
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}
variable (split : Set α → Set ℚ → Set α → Set ℚ × Set ℚ)
variable (X : ℕ → Set α) (Δ : Set α)

theorem Scott1980.Neighborhood.atomU_congr {δ δ' : ℕ → Bool} {n : ℕ} (h : ∀ i < n, δ i = δ' i) :
    atomU split X Δ δ n = atomU split X Δ δ' n := by sorry

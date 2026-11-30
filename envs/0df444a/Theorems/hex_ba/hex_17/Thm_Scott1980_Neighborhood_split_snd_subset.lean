-- Prove2me | Theorems.hex_ba.hex_17.Thm_Scott1980_Neighborhood_split_snd_subset
-- name    : Scott1980.Neighborhood.split_snd_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:01:16.558356+00:00
-- url     : https://prove2.me/theorems/ba1770e0-eab0-54a8-b7cd-f3a738b5b586
-- title:
--   Neighborhood: split snd subset
-- statement:
--   **A splitting operation's second output is a subset of `B`** (`J ⊆ B`, from `I ∪ J = B`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L225-L228
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L225-L228

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Mathlib.Data.Fintype.Pi
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}

theorem Scott1980.Neighborhood.split_snd_subset {split : Set α → Set ℚ → Set α → Set ℚ × Set ℚ} (hsplit : SplitSpec split)
    {A : Set α} {B : Set ℚ} (hAB : A = ∅ ↔ B = ∅)
    (hBU : B = ∅ ∨ U.mem B) (Xn : Set α) : (split A B Xn).2 ⊆ B := by sorry

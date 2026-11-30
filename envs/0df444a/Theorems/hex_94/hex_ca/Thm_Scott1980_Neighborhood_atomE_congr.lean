-- Prove2me | Theorems.hex_94.hex_ca.Thm_Scott1980_Neighborhood_atomE_congr
-- name    : Scott1980.Neighborhood.atomE_congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:10:48.645138+00:00
-- url     : https://prove2.me/theorems/94cadb4f-2050-55a3-8f63-d7c6d1661d56
-- title:
--   Neighborhood: atom E congr
-- statement:
--   Extending/changing `δ` at or beyond position `n` does not change `atomE E split X Δ δ n`
--   (mirrors `atomU_congr`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812cYseq.lean#L76-L86
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812cYseq.lean#L76-L86

import Definitions.hex_30.hex_7a.Def_Scott1980_Neighborhood_Exercise812c
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Definitions.hex_fa.hex_43.Def_Scott1980_Neighborhood_Exercise812cYseq
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α γ : Type*}
variable (E : NeighborhoodSystem γ) (split : Set α → Set γ → Set α → Set γ × Set γ)
variable (X : ℕ → Set α) (Δ : Set α)

theorem Scott1980.Neighborhood.atomE_congr {δ δ' : ℕ → Bool} {n : ℕ} (h : ∀ i < n, δ i = δ' i) :
    atomE E split X Δ δ n = atomE E split X Δ δ' n := by sorry

-- Prove2me | Theorems.hex_9d.hex_a1.Thm_Scott1980_Neighborhood_YseqE_subset_master
-- name    : Scott1980.Neighborhood.YseqE_subset_master
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:24:51.395466+00:00
-- url     : https://prove2.me/theorems/9da1d9a7-424e-5b57-b2f0-1306b9892989
-- title:
--   Neighborhood: Yseq E subset master
-- statement:
--   `YseqE E split X Δ n` is always a subset of `E.master`. Needed by `transfer_inter_eq_iffE`
--   below; mirrors `Yseq_subset_master` (`Theorem88.lean`), pulled forward from 8.12(c)(vi)(3)'s
--   planned scope since `transfer_inter_eq_iff`'s proof genuinely depends on it.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812cYseq.lean#L393-L395
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812cYseq.lean#L393-L395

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

theorem Scott1980.Neighborhood.YseqE_subset_master (n : ℕ) : YseqE E split X Δ n ⊆ E.master := by sorry

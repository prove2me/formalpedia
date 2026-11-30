-- Prove2me | Theorems.hex_aa.hex_ae.Thm_Scott1980_Neighborhood_YseqE_nonempty_of_mem
-- name    : Scott1980.Neighborhood.YseqE_nonempty_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:52:47.845136+00:00
-- url     : https://prove2.me/theorems/aaaea51b-38de-43bb-8fea-8560ee623ee1
-- title:
--   Neighborhood: Yseq E nonempty of mem
-- statement:
--   If `x ∈ X n` (and `x ∈ Δ`), then `YseqE E split X Δ n` is non-empty. Mirrors
--   `Yseq_nonempty_of_mem`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812cYseq.lean#L475-L500
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812cYseq.lean#L475-L500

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

theorem Scott1980.Neighborhood.YseqE_nonempty_of_mem {n : ℕ} {x : α} (hxΔ : x ∈ Δ) (hxn : x ∈ X n) :
    (YseqE E split X Δ n).Nonempty := by sorry

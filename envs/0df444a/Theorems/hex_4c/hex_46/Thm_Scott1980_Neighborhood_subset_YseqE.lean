-- Prove2me | Theorems.hex_4c.hex_46.Thm_Scott1980_Neighborhood_subset_YseqE
-- name    : Scott1980.Neighborhood.subset_YseqE
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:10:53.210709+00:00
-- url     : https://prove2.me/theorems/4c46a0d4-cb89-5821-bd0e-75221ecda784
-- title:
--   Neighborhood: subset Yseq E
-- statement:
--   The Neighborhood construction uses the subset Yseq E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812cYseq.lean#L185-L187
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812cYseq.lean#L185-L187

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
omit hΔ hEmne hsplit

theorem Scott1980.Neighborhood.subset_YseqE {n : ℕ} (δ' : Fin n → Bool) :
    atomE E split X Δ (extendTrue δ') (n + 1) ⊆ YseqE E split X Δ n := by sorry

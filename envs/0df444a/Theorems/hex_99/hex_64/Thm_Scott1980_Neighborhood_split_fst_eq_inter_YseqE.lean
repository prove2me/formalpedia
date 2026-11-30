-- Prove2me | Theorems.hex_99.hex_64.Thm_Scott1980_Neighborhood_split_fst_eq_inter_YseqE
-- name    : Scott1980.Neighborhood.split_fst_eq_inter_YseqE
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:14:36.581689+00:00
-- url     : https://prove2.me/theorems/99641cca-2d70-5565-822c-8d92b3176fca
-- title:
--   Neighborhood: split fst eq inter Yseq E
-- statement:
--   **The "I-formula", generalizing `split_fst_eq_inter_Yseq`**: the "+"-piece chosen when
--   splitting the depth-`n` atom for `δ` against `X n` is *exactly* the intersection of that atom with
--   `YseqE E split X Δ n`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812cYseq.lean#L192-L233
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812cYseq.lean#L192-L233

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

theorem Scott1980.Neighborhood.split_fst_eq_inter_YseqE (δ : ℕ → Bool) (n : ℕ) :
    (split (genAtom X Δ δ n) (atomE E split X Δ δ n) (X n)).1 =
      atomE E split X Δ δ n ∩ YseqE E split X Δ n := by sorry

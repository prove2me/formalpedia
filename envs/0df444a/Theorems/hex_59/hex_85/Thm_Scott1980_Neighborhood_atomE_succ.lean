-- Prove2me | Theorems.hex_59.hex_85.Thm_Scott1980_Neighborhood_atomE_succ
-- name    : Scott1980.Neighborhood.atomE_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:09:59.016732+00:00
-- url     : https://prove2.me/theorems/59854e65-7bad-5e17-9af4-4a32ecdb4666
-- title:
--   Neighborhood: atom E succ
-- statement:
--   The Neighborhood construction uses the atom E succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812cYseq.lean#L69-L72
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812cYseq.lean#L69-L72

import Definitions.hex_30.hex_7a.Def_Scott1980_Neighborhood_Exercise812c
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Definitions.hex_fa.hex_43.Def_Scott1980_Neighborhood_Exercise812cYseq
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α γ : Type*}
variable (E : NeighborhoodSystem γ) (split : Set α → Set γ → Set α → Set γ × Set γ)
variable (X : ℕ → Set α) (Δ : Set α)

theorem Scott1980.Neighborhood.atomE_succ (δ : ℕ → Bool) (n : ℕ) :
    atomE E split X Δ δ (n + 1) =
      if δ n then (split (genAtom X Δ δ n) (atomE E split X Δ δ n) (X n)).1
      else (split (genAtom X Δ δ n) (atomE E split X Δ δ n) (X n)).2 := by sorry

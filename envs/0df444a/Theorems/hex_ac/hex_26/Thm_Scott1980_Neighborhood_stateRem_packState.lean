-- Prove2me | Theorems.hex_ac.hex_26.Thm_Scott1980_Neighborhood_stateRem_packState
-- name    : Scott1980.Neighborhood.stateRem_packState
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:54:37.061323+00:00
-- url     : https://prove2.me/theorems/ac263131-2c4d-5e8d-9cce-b7380f38c67a
-- title:
--   Neighborhood: state Rem pack State
-- statement:
--   The Neighborhood construction uses the state Rem pack State property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L176-L177
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L176-L177

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {E : NeighborhoodSystem α} (Q : ComputablePresentation E)

theorem Scott1980.Neighborhood.stateRem_packState (a b c d : ℕ) : stateRem (packState a b c d) = a := by sorry

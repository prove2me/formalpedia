-- Prove2me | Theorems.hex_b1.hex_aa.Thm_Scott1980_Neighborhood_stateCode_packState
-- name    : Scott1980.Neighborhood.stateCode_packState
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:54:59.002185+00:00
-- url     : https://prove2.me/theorems/b1aa2884-74e1-53e6-9439-6965402c5e0a
-- title:
--   Neighborhood: state Code pack State
-- statement:
--   The Neighborhood construction uses the state Code pack State property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L182-L183
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L182-L183

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {E : NeighborhoodSystem α} (Q : ComputablePresentation E)

theorem Scott1980.Neighborhood.stateCode_packState (a b c d : ℕ) : stateCode (packState a b c d) = d := by sorry

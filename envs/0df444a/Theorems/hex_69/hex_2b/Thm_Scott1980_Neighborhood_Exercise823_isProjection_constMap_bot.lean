-- Prove2me | Theorems.hex_69.hex_2b.Thm_Scott1980_Neighborhood_Exercise823_isProjection_constMap_bot
-- name    : Scott1980.Neighborhood.Exercise823.isProjection_constMap_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:07:05.345354+00:00
-- url     : https://prove2.me/theorems/692be2c3-3b15-539f-99a9-51679061fa88
-- title:
--   Exercise823: is Projection const Map bot
-- statement:
--   The Exercise823 construction uses the is Projection const Map bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise823.lean#L153-L155
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise823.lean#L153-L155

import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_51.hex_9e.Def_Scott1980_Neighborhood_Exercise816
import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6
open Scott1980.Neighborhood.Exercise823
variable {α : Type} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.Exercise823.isProjection_constMap_bot (E : NeighborhoodSystem α) :
    IsProjection (constMap E E.bot) := by sorry

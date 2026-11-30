-- Prove2me | Theorems.hex_be.hex_5c.Thm_Scott1980_Neighborhood_Exercise823_constMap_bot_le_idMap
-- name    : Scott1980.Neighborhood.Exercise823.constMap_bot_le_idMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:06:56.895801+00:00
-- url     : https://prove2.me/theorems/be5cee3c-1213-5761-ae91-6eed48dba822
-- title:
--   Exercise823: const Map bot le id Map
-- statement:
--   The Exercise823 construction uses the const Map bot le id Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise823.lean#L146-L151
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise823.lean#L146-L151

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

theorem Scott1980.Neighborhood.Exercise823.constMap_bot_le_idMap (E : NeighborhoodSystem α) :
    constMap E E.bot ≤ idMap E := by sorry

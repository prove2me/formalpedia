-- Prove2me | Theorems.hex_51.hex_5e.Thm_Scott1980_Neighborhood_Exercise823_isRetraction_constMap_bot
-- name    : Scott1980.Neighborhood.Exercise823.isRetraction_constMap_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:08:09.214148+00:00
-- url     : https://prove2.me/theorems/515ed154-3d43-4d5f-9184-98a6711dd370
-- title:
--   Exercise823: is Retraction const Map bot
-- statement:
--   The Exercise823 construction uses the is Retraction const Map bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise823.lean#L134-L144
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise823.lean#L134-L144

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

theorem Scott1980.Neighborhood.Exercise823.isRetraction_constMap_bot (E : NeighborhoodSystem α) :
    IsRetraction (constMap E E.bot) := by sorry

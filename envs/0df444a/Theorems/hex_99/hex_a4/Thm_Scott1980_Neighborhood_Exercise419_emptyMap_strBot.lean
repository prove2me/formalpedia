-- Prove2me | Theorems.hex_99.hex_a4.Thm_Scott1980_Neighborhood_Exercise419_emptyMap_strBot
-- name    : Scott1980.Neighborhood.Exercise419.emptyMap_strBot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:26:25.324133+00:00
-- url     : https://prove2.me/theorems/99a4cf70-66fa-559e-8a11-05b5295ab35e
-- title:
--   Exercise419: empty Map str Bot
-- statement:
--   The Exercise419 construction uses the empty Map str Bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise419.lean#L238-L241
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise419.lean#L238-L241

import Definitions.hex_75.hex_80.Def_Scott1980_Neighborhood_Example44
import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
import Definitions.hex_31.hex_25.Def_Scott1980_Neighborhood_Exercise419
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise419
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44
variable {β : Type*}
local notation "𝕥" => Example23.trueElt
local notation "𝕗" => Example23.falseElt

theorem Scott1980.Neighborhood.Exercise419.emptyMap_strBot (σ : Str) :
    emptyMap.toElementMap (strBot σ) = headValC T T.bot 𝕗 𝕗 σ := by sorry

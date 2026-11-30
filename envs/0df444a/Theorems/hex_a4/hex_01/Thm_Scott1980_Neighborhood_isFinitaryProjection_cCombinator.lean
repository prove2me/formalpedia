-- Prove2me | Theorems.hex_a4.hex_01.Thm_Scott1980_Neighborhood_isFinitaryProjection_cCombinator
-- name    : Scott1980.Neighborhood.isFinitaryProjection_cCombinator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:47:21.994764+00:00
-- url     : https://prove2.me/theorems/a4017ffc-73af-511b-87ce-9289ed76843c
-- title:
--   Neighborhood: is Finitary Projection c Combinator
-- statement:
--   The Neighborhood construction uses the is Finitary Projection c Combinator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise825FixedPoint.lean#L126-L127
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise825FixedPoint.lean#L126-L127

import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Definitions.hex_2a.hex_84.Def_Scott1980_Neighborhood_Exercise715
import Definitions.hex_c8.hex_81.Def_Scott1980_Neighborhood_Exercise825Pow
import Definitions.hex_5b.hex_bb.Def_Scott1980_Neighborhood_Exercise825Embed
import Definitions.hex_5c.hex_f8.Def_Scott1980_Neighborhood_Exercise825Closing
import Definitions.hex_6f.hex_07.Def_Scott1980_Neighborhood_Exercise820
import Definitions.hex_8f.hex_25.Def_Scott1980_Neighborhood_Exercise825FixedPoint
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.isFinitaryProjection_cCombinator : IsFinitaryProjection cCombinator := by sorry

-- Prove2me | Theorems.hex_88.hex_d0.Thm_Scott1980_Neighborhood_isFinitaryProjection_piDType
-- name    : Scott1980.Neighborhood.isFinitaryProjection_piDType
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:58:25.489817+00:00
-- url     : https://prove2.me/theorems/88d09f0c-eae3-5979-bd55-7f46c0e1a97b
-- title:
--   Neighborhood: is Finitary Projection pi DType
-- statement:
--   The Neighborhood construction uses the is Finitary Projection pi DType property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L670-L674
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L670-L674

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.isFinitaryProjection_piDType (d : ApproximableMap U U) (s : U.Element) :
    IsFinitaryProjection (piDType d s) := by sorry

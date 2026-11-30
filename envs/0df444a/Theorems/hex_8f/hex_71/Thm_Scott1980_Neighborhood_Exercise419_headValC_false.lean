-- Prove2me | Theorems.hex_8f.hex_71.Thm_Scott1980_Neighborhood_Exercise419_headValC_false
-- name    : Scott1980.Neighborhood.Exercise419.headValC_false
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:25:58.258962+00:00
-- url     : https://prove2.me/theorems/8f714c3c-b61e-5be6-badd-a6a6306cbd9f
-- title:
--   Exercise419: head Val C false
-- statement:
--   The Exercise419 construction uses the head Val C false property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise419.lean#L103-L104
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise419.lean#L103-L104

import Definitions.hex_75.hex_80.Def_Scott1980_Neighborhood_Example44
import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
import Definitions.hex_31.hex_25.Def_Scott1980_Neighborhood_Exercise419
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise419
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44
variable {β : Type*}

theorem Scott1980.Neighborhood.Exercise419.headValC_false (V : NeighborhoodSystem β) (z a0 a1 : V.Element) (σ : Str) :
    headValC V z a0 a1 (false :: σ) = a0 := by sorry

attribute [defeq] Scott1980.Neighborhood.Exercise419.headValC_false

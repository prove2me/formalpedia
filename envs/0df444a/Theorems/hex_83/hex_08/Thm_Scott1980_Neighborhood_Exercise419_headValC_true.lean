-- Prove2me | Theorems.hex_83.hex_08.Thm_Scott1980_Neighborhood_Exercise419_headValC_true
-- name    : Scott1980.Neighborhood.Exercise419.headValC_true
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:26:02.525396+00:00
-- url     : https://prove2.me/theorems/8308dbb0-10c2-5753-a79d-8815d381723e
-- title:
--   Exercise419: head Val C true
-- statement:
--   The Exercise419 construction uses the head Val C true property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise419.lean#L105-L106
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise419.lean#L105-L106

import Definitions.hex_75.hex_80.Def_Scott1980_Neighborhood_Example44
import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
import Definitions.hex_31.hex_25.Def_Scott1980_Neighborhood_Exercise419
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise419
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44
variable {β : Type*}

theorem Scott1980.Neighborhood.Exercise419.headValC_true (V : NeighborhoodSystem β) (z a0 a1 : V.Element) (σ : Str) :
    headValC V z a0 a1 (true :: σ) = a1 := by sorry

attribute [defeq] Scott1980.Neighborhood.Exercise419.headValC_true

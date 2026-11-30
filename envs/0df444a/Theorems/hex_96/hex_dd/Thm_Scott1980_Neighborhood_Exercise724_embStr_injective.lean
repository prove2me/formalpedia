-- Prove2me | Theorems.hex_96.hex_dd.Thm_Scott1980_Neighborhood_Exercise724_embStr_injective
-- name    : Scott1980.Neighborhood.Exercise724.embStr_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:36:01.629657+00:00
-- url     : https://prove2.me/theorems/96dd941f-71d0-58f7-8f12-ab1bef6d9f91
-- title:
--   Exercise724: emb Str injective
-- statement:
--   `embStr` is injective.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise724.lean#L861-L862
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise724.lean#L861-L862

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_17.hex_06.Def_Scott1980_Neighborhood_Exercise724
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise724
open NeighborhoodSystem Domain.Recursive

theorem Scott1980.Neighborhood.Exercise724.embStr_injective : Function.Injective embStr := by sorry

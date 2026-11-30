-- Prove2me | Theorems.hex_6e.hex_1a.Thm_Scott1980_Neighborhood_Exercise215_basicOpen_empty_eq_singleton_top
-- name    : Scott1980.Neighborhood.Exercise215.basicOpen_empty_eq_singleton_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:26:17.182584+00:00
-- url     : https://prove2.me/theorems/6e1a6b2c-5b94-5e07-bdd5-da6acf6fded1
-- title:
--   Exercise215: basic Open empty eq singleton top
-- statement:
--   The open point `{⊤}` is the basic open `[∅]`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise215.lean#L143-L146
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise215.lean#L143-L146

import Definitions.hex_d3.hex_d2.Def_Scott1980_Neighborhood_Exercise213
import Definitions.hex_aa.hex_a0.Def_Scott1980_Neighborhood_Exercise215
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise215
open Scott1980.Neighborhood NeighborhoodSystem

theorem Scott1980.Neighborhood.Exercise215.basicOpen_empty_eq_singleton_top : O.basicOpen ∅ = {topElt} := by sorry

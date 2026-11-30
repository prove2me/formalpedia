-- Prove2me | Theorems.hex_86.hex_41.Thm_Scott1980_Neighborhood_Example44_altElt_eq
-- name    : Scott1980.Neighborhood.Example44.altElt_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:48:04.281436+00:00
-- url     : https://prove2.me/theorems/864115f9-6a4c-53b6-baf1-7edf4ee2e9f3
-- title:
--   Example44: alt Elt eq
-- statement:
--   `a = 0(1a)`: `altElt` satisfies Scott's defining equation.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example44.lean#L192-L194
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example44.lean#L192-L194

import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_75.hex_80.Def_Scott1980_Neighborhood_Example44
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example44
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB

theorem Scott1980.Neighborhood.Example44.altElt_eq : (consMap false).toElementMap ((consMap true).toElementMap altElt) = altElt := by sorry

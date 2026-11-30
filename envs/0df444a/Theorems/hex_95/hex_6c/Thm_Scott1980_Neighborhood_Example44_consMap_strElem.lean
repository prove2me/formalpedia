-- Prove2me | Theorems.hex_95.hex_6c.Thm_Scott1980_Neighborhood_Example44_consMap_strElem
-- name    : Scott1980.Neighborhood.Example44.consMap_strElem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:45:39.116491+00:00
-- url     : https://prove2.me/theorems/956ceac7-ac5b-5dd7-8708-412db8893e4d
-- title:
--   Example44: cons Map str Elem
-- statement:
--   `bx` on a total element: `b(σ) = (bσ)` (prepend the bit to a finite sequence).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example44.lean#L171-L182
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example44.lean#L171-L182

import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_75.hex_80.Def_Scott1980_Neighborhood_Example44
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example44
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB

theorem Scott1980.Neighborhood.Example44.consMap_strElem (b : Bool) (σ : Str) :
    (consMap b).toElementMap (strElem σ) = strElem (b :: σ) := by sorry

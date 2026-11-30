-- Prove2me | Theorems.hex_71.hex_ca.Thm_Scott1980_Neighborhood_Exercise425_consMap_oneElem
-- name    : Scott1980.Neighborhood.Exercise425.consMap_oneElem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:34:49.325287+00:00
-- url     : https://prove2.me/theorems/71cacd51-f1ca-5802-9e9e-69f73ac46702
-- title:
--   Exercise425: cons Map one Elem
-- statement:
--   `1·(1ⁿ) = 1ⁿ⁺¹`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise425.lean#L176-L186
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise425.lean#L176-L186

import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
import Mathlib.Tactic
import Definitions.hex_42.hex_aa.Def_Scott1980_Neighborhood_Exercise425
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise425
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.Exercise425.consMap_oneElem (n : ℕ) : consMap.toElementMap (oneElem n) = oneElem (n + 1) := by sorry

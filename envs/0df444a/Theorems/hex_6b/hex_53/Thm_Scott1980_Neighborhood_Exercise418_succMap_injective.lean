-- Prove2me | Theorems.hex_6b.hex_53.Thm_Scott1980_Neighborhood_Exercise418_succMap_injective
-- name    : Scott1980.Neighborhood.Exercise418.succMap_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:21:51.578433+00:00
-- url     : https://prove2.me/theorems/6b530fca-39c9-571e-94ef-432c90d4c9fc
-- title:
--   Exercise418: succ Map injective
-- statement:
--   **Exercise 4.18 (Scott 1981, PRG-19).** `succ` is injective on the total elements.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise418.lean#L95-L99
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise418.lean#L95-L99

import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
import Definitions.hex_5f.hex_ce.Def_Scott1980_Neighborhood_Exercise418
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise418
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap Example43

theorem Scott1980.Neighborhood.Exercise418.succMap_injective {n m : ℕ}
    (h : succMap.toElementMap (natElem n) = succMap.toElementMap (natElem m)) : n = m := by sorry

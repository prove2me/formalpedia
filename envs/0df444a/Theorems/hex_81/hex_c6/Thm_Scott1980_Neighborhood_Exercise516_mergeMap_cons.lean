-- Prove2me | Theorems.hex_81.hex_c6.Thm_Scott1980_Neighborhood_Exercise516_mergeMap_cons
-- name    : Scott1980.Neighborhood.Exercise516.mergeMap_cons
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:45:19.261008+00:00
-- url     : https://prove2.me/theorems/81c6a53e-7527-5d8e-8221-68327d12fd92
-- title:
--   Exercise516: merge Map cons
-- statement:
--   **Exercise 5.16 (Scott 1981, PRG-19).** The defining recursion of `merge`:
--   `merge(εx, δy) = ε·δ·merge(x, y)` for all `x, y ∈ |C|` and bits `ε, δ`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516.lean#L483-L498
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516.lean#L483-L498

import Definitions.hex_31.hex_25.Def_Scott1980_Neighborhood_Exercise419
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419
variable {β : Type*}

theorem Scott1980.Neighborhood.Exercise516.mergeMap_cons (ε δ : Bool) (x y : C.Element) :
    mergeMap.toElementMap
        (pair ((consMap ε).toElementMap x) ((consMap δ).toElementMap y))
      = (consMap ε).toElementMap
          ((consMap δ).toElementMap (mergeMap.toElementMap (pair x y))) := by sorry

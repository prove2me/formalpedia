-- Prove2me | Theorems.hex_b2.hex_0f.Thm_Scott1980_Neighborhood_Exercise412_no_greatest_fixedPoint
-- name    : Scott1980.Neighborhood.Exercise412.no_greatest_fixedPoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:31.963676+00:00
-- url     : https://prove2.me/theorems/b20f745b-e126-528d-afc2-3032f8089e4e
-- title:
--   Exercise412: no greatest fixed Point
-- statement:
--   **Exercise 4.12 (Scott 1981, PRG-19).** `I_T` has no *greatest* (hence no maximum) fixed point:
--   the two total elements `elemZero`, `elemOne` are both fixed points, are incomparable, and no element
--   dominates both.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise412.lean#L79-L88
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise412.lean#L79-L88

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_ee.hex_59.Def_Scott1980_Neighborhood_Example12
import Definitions.hex_65.hex_ab.Def_Scott1980_Neighborhood_Exercise412
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise412
open NeighborhoodSystem ApproximableMap Example12 Example12.neighborhoodSystem

theorem Scott1980.Neighborhood.Exercise412.no_greatest_fixedPoint :
    ¬ ∃ z : T.Element, (idMap T).toElementMap z = z ∧
      ∀ x, (idMap T).toElementMap x = x → x ≤ z := by sorry

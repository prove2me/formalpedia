-- Prove2me | Theorems.hex_57.hex_39.Thm_Scott1980_Neighborhood_Exercise412_elemZero_not_le_elemOne
-- name    : Scott1980.Neighborhood.Exercise412.elemZero_not_le_elemOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:23:28.203683+00:00
-- url     : https://prove2.me/theorems/57394bb8-aeb6-5cb3-af9a-9da016c127a0
-- title:
--   Exercise412: elem Zero not le elem One
-- statement:
--   The two total elements are incomparable: `elemZero ⋢ elemOne`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise412.lean#L66-L70
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise412.lean#L66-L70

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_ee.hex_59.Def_Scott1980_Neighborhood_Example12
import Definitions.hex_65.hex_ab.Def_Scott1980_Neighborhood_Exercise412
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise412
open NeighborhoodSystem ApproximableMap Example12 Example12.neighborhoodSystem

theorem Scott1980.Neighborhood.Exercise412.elemZero_not_le_elemOne : ¬ elemZero ≤ elemOne := by sorry

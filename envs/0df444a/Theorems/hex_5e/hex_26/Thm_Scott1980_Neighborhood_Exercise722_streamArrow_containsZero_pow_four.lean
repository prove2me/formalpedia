-- Prove2me | Theorems.hex_5e.hex_26.Thm_Scott1980_Neighborhood_Exercise722_streamArrow_containsZero_pow_four
-- name    : Scott1980.Neighborhood.Exercise722.streamArrow_containsZero_pow_four
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:36:09.660201+00:00
-- url     : https://prove2.me/theorems/5e2673a4-6079-5151-b6c2-f6baf5aa4f97
-- title:
--   Exercise722: stream Arrow contains Zero pow four
-- statement:
--   **Scott's fourth equation (the concrete numeric instance).** `01⃗·01⃗·01⃗·01⃗ = 01⃗·01⃗`, for
--   `01⃗ := streamArrow [false, true]`. Follows from `streamArrow_mul_self` applied twice.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722.lean#L415-L420
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722.lean#L415-L420

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Mathlib.Data.Set.Insert
import Definitions.hex_b3.hex_ca.Def_Scott1980_Neighborhood_Exercise722
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.Exercise722.streamArrow_containsZero_pow_four :
    mulElem
        (mulElem (streamArrow [false, true]) (streamArrow [false, true]))
        (mulElem (streamArrow [false, true]) (streamArrow [false, true]))
      = mulElem (streamArrow [false, true]) (streamArrow [false, true]) := by sorry

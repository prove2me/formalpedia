-- Prove2me | Theorems.hex_99.hex_2f.Thm_Scott1980_Neighborhood_piD_toElementMap_mem_iff
-- name    : Scott1980.Neighborhood.piD_toElementMap_mem_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:58:10.125332+00:00
-- url     : https://prove2.me/theorems/992f87a2-4127-5a66-ae53-555d5bc2dc4f
-- title:
--   Neighborhood: pi D to Element Map mem iff
-- statement:
--   **Exercise 8.27(b)(3)(a).** `hii`'s LHS, reduced to a literal membership test: no abstract
--   "funSpace element" reasoning left, purely `piDApply d (toApproxMap x) ∈ Y` as an actual map/set.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L561-L566
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L561-L566

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.piD_toElementMap_mem_iff (d : ApproximableMap U U) (x : (funSpace U U).Element)
    {Y : Set (ApproximableMap U U)} :
    ((piD d).toElementMap x).mem Y ↔
      (funSpace U U).mem Y ∧ piDApply d (toApproxMap x) ∈ Y := by sorry

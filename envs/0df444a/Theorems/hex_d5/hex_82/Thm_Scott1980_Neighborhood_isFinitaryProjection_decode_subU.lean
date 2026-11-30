-- Prove2me | Theorems.hex_d5.hex_82.Thm_Scott1980_Neighborhood_isFinitaryProjection_decode_subU
-- name    : Scott1980.Neighborhood.isFinitaryProjection_decode_subU
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:48:53.150132+00:00
-- url     : https://prove2.me/theorems/d5824b13-178a-5acb-9ea5-df09f9c42398
-- title:
--   Neighborhood: is Finitary Projection decode sub U
-- statement:
--   **The key lemma: `j_→(subU(z))` is always a finitary projection of `𝒰`, for any `z`.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L243-L246
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L243-L246

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.isFinitaryProjection_decode_subU (z : U.Element) :
    IsFinitaryProjection (toApproxMap (jArrow.toElementMap (subU.toElementMap z))) := by sorry

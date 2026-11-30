-- Prove2me | Theorems.hex_d9.hex_0d.Thm_Scott1980_Neighborhood_Exercise508_Kelem_apply
-- name    : Scott1980.Neighborhood.Exercise508.Kelem_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:01:26.521862+00:00
-- url     : https://prove2.me/theorems/d90dafee-426c-569e-b195-0f282e9f24e8
-- title:
--   Exercise508: Kelem apply
-- statement:
--   `K(c)(x) = c`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise508.lean#L150-L155
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise508.lean#L150-L155

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_8a.hex_86.Def_Scott1980_Neighborhood_Exercise508
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise508
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α β γ : Type*}
variable {αx αa αb : Type*}
  {Vx : NeighborhoodSystem αx} {Va : NeighborhoodSystem αa} {Vb : NeighborhoodSystem αb}

theorem Scott1980.Neighborhood.Exercise508.Kelem_apply (A X : Dom) (c : A.sys.Element) (x : X.sys.Element) :
    (toApproxMap ((toApproxMap (Kelem A X)).toElementMap c)).toElementMap x = c := by sorry

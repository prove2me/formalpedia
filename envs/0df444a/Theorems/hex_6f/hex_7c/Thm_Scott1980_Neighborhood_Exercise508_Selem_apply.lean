-- Prove2me | Theorems.hex_6f.hex_7c.Thm_Scott1980_Neighborhood_Exercise508_Selem_apply
-- name    : Scott1980.Neighborhood.Exercise508.Selem_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:02:12.541126+00:00
-- url     : https://prove2.me/theorems/6f7c6481-03f0-5d36-af31-11814ceddbde
-- title:
--   Exercise508: Selem apply
-- statement:
--   `S(F)(G)(x) = F(x)(G(x))`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise508.lean#L158-L163
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise508.lean#L158-L163

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_8a.hex_86.Def_Scott1980_Neighborhood_Exercise508
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise508
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α β γ : Type*}
variable {αx αa αb : Type*}
  {Vx : NeighborhoodSystem αx} {Va : NeighborhoodSystem αa} {Vb : NeighborhoodSystem αb}

theorem Scott1980.Neighborhood.Exercise508.Selem_apply (X A B : Dom)
    (F : (X.arrow (A.arrow B)).sys.Element) (G : (X.arrow A).sys.Element) (x : X.sys.Element) :
    (toApproxMap ((toApproxMap ((toApproxMap (Selem X A B)).toElementMap F)).toElementMap G)).toElementMap x
      = (toApproxMap ((toApproxMap F).toElementMap x)).toElementMap ((toApproxMap G).toElementMap x) := by sorry

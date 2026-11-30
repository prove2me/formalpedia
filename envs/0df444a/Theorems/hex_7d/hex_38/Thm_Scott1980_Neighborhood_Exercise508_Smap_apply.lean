-- Prove2me | Theorems.hex_7d.hex_38.Thm_Scott1980_Neighborhood_Exercise508_Smap_apply
-- name    : Scott1980.Neighborhood.Exercise508.Smap_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:58:38.928731+00:00
-- url     : https://prove2.me/theorems/7d38b3e0-289d-5757-be74-7424481974e8
-- title:
--   Exercise508: Smap apply
-- statement:
--   The defining equation of `S`: `S(F)(G)(x) = F(x)(G(x))`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise508.lean#L107-L113
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise508.lean#L107-L113

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_8a.hex_86.Def_Scott1980_Neighborhood_Exercise508
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise508
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α β γ : Type*}
variable {αx αa αb : Type*}
  {Vx : NeighborhoodSystem αx} {Va : NeighborhoodSystem αa} {Vb : NeighborhoodSystem αb}

theorem Scott1980.Neighborhood.Exercise508.Smap_apply (F : (funSpace Vx (funSpace Va Vb)).Element) (G : (funSpace Vx Va).Element)
    (x : Vx.Element) :
    (toApproxMap ((toApproxMap ((Smap Vx Va Vb).toElementMap F)).toElementMap G)).toElementMap x
      = (toApproxMap ((toApproxMap F).toElementMap x)).toElementMap ((toApproxMap G).toElementMap x) := by sorry

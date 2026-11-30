-- Prove2me | Theorems.hex_73.hex_7b.Thm_NRR_Geometry_continuous_planarPerimeter_integrand
-- name    : NRR.Geometry.continuous_planarPerimeter_integrand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:13:31.835105+00:00
-- url     : https://prove2.me/theorems/737bba5d-fabf-5d50-9f2f-9fbd4f4a3fd8
-- title:
--   Geometry: continuous planar Perimeter integrand
-- statement:
--   The Cauchy perimeter integrand `θ ↦ w_K(circleVec θ)` is continuous.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeter.lean#L59-L62
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeter.lean#L59-L62

import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory ConvexBody

theorem NRR.Geometry.continuous_planarPerimeter_integrand
    (K : ConvexBody Plane) :
    Continuous fun θ : ℝ => widthFunction K (circleVec θ) := by sorry

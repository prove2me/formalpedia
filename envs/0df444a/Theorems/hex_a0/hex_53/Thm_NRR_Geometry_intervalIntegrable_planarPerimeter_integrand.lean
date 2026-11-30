-- Prove2me | Theorems.hex_a0.hex_53.Thm_NRR_Geometry_intervalIntegrable_planarPerimeter_integrand
-- name    : NRR.Geometry.intervalIntegrable_planarPerimeter_integrand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:56:23.737564+00:00
-- url     : https://prove2.me/theorems/a053acba-861d-4012-a4ca-9cba7d637a77
-- title:
--   Geometry: interval Integrable planar Perimeter integrand
-- statement:
--   The Cauchy perimeter integrand is interval-integrable on `[0, 2π]`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeter.lean#L65-L70
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeter.lean#L65-L70

import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory ConvexBody

theorem NRR.Geometry.intervalIntegrable_planarPerimeter_integrand
    (K : ConvexBody Plane) :
    IntervalIntegrable
      (fun θ : ℝ => widthFunction K (circleVec θ))
      volume 0 (2 * Real.pi) := by sorry

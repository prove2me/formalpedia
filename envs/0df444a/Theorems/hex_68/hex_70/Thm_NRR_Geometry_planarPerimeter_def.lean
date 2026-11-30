-- Prove2me | Theorems.hex_68.hex_70.Thm_NRR_Geometry_planarPerimeter_def
-- name    : NRR.Geometry.planarPerimeter_def
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:55:11.350054+00:00
-- url     : https://prove2.me/theorems/6870a750-4a85-5edd-95cc-276a22ea2c79
-- title:
--   Geometry: planar Perimeter def
-- statement:
--   Definitional unfolding of `planarPerimeter`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeter.lean#L51-L56
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeter.lean#L51-L56

import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory ConvexBody

theorem NRR.Geometry.planarPerimeter_def
    (K : ConvexBody Plane) :
    planarPerimeter K =
      (1 / 2 : ℝ) * ∫ θ in 0..(2 * Real.pi),
        widthFunction K (circleVec θ) := by sorry

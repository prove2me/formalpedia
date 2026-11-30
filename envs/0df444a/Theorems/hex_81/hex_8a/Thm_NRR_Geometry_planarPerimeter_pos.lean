-- Prove2me | Theorems.hex_81.hex_8a.Thm_NRR_Geometry_planarPerimeter_pos
-- name    : NRR.Geometry.planarPerimeter_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:19:44.508879+00:00
-- url     : https://prove2.me/theorems/818a2d54-d770-5665-b933-4246828857bd
-- title:
--   Geometry: planar Perimeter pos
-- statement:
--   **Strict positivity.** The planar perimeter of a convex body is strictly positive.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeterBasic.lean#L75-L83
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeterBasic.lean#L75-L83

import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Definitions.hex_31.hex_26.Def_NRR_Geometry_ConvexBody_PlanarPerimeterBasic
set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory ConvexBody

theorem NRR.Geometry.planarPerimeter_pos
    (K : ConvexBody Plane) :
    0 < planarPerimeter K := by sorry

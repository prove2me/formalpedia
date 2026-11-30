-- Prove2me | Theorems.hex_95.hex_1e.Thm_NRR_Geometry_planarPerimeter_ext
-- name    : NRR.Geometry.planarPerimeter_ext
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:22:47.698146+00:00
-- url     : https://prove2.me/theorems/951ec815-dd4a-5da2-bdb6-d34433108b54
-- title:
--   Geometry: planar Perimeter ext
-- statement:
--   **Extensionality.** The planar perimeter depends only on the underlying set of the convex
--   body, here in pointwise-membership form.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeterBasic.lean#L29-L34
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeterBasic.lean#L29-L34

import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Definitions.hex_31.hex_26.Def_NRR_Geometry_ConvexBody_PlanarPerimeterBasic
set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory ConvexBody

theorem NRR.Geometry.planarPerimeter_ext
    {K L : ConvexBody Plane}
    (h : ∀ x, x ∈ (K : Set Plane) ↔ x ∈ (L : Set Plane)) :
    planarPerimeter K = planarPerimeter L := by sorry

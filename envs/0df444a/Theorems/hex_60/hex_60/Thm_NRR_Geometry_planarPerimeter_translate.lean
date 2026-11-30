-- Prove2me | Theorems.hex_60.hex_60.Thm_NRR_Geometry_planarPerimeter_translate
-- name    : NRR.Geometry.planarPerimeter_translate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:03:30.390125+00:00
-- url     : https://prove2.me/theorems/6060db22-74bf-41c0-9f35-b95548a4d89d
-- title:
--   Geometry: planar Perimeter translate
-- statement:
--   **Translation invariance** of the planar perimeter.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeterTransform.lean#L55-L62
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeterTransform.lean#L55-L62

import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Definitions.hex_a2.hex_6f.Def_NRR_Geometry_ConvexBody_WidthIdentities
import Definitions.hex_51.hex_fc.Def_NRR_Geometry_ConvexBody_PlanarPerimeterTransform
set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory ConvexBody

theorem NRR.Geometry.planarPerimeter_translate
    (K : ConvexBody Plane) (a : Plane) :
    planarPerimeter (K.translate a) = planarPerimeter K := by sorry

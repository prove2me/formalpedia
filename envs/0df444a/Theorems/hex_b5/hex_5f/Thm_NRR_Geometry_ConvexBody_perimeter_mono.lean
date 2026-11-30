-- Prove2me | Theorems.hex_b5.hex_5f.Thm_NRR_Geometry_ConvexBody_perimeter_mono
-- name    : NRR.Geometry.ConvexBody.perimeter_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:34:18.528999+00:00
-- url     : https://prove2.me/theorems/b55f0308-c60b-5b22-8495-78119bad2241
-- title:
--   Convex Body: perimeter mono
-- statement:
--   Monotonicity of perimeter under inclusion of convex bodies.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/AreaPerimeter.lean#L46-L48
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/AreaPerimeter.lean#L46-L48

import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_b3.hex_49.Def_NRR_SupportFunction
import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Definitions.hex_31.hex_26.Def_NRR_Geometry_ConvexBody_PlanarPerimeterBasic
import Definitions.hex_51.hex_fc.Def_NRR_Geometry_ConvexBody_PlanarPerimeterTransform
import Definitions.hex_52.hex_0d.Def_NRR_Geometry_ConvexBody_PlanarPerimeterMonotonicity
import Definitions.hex_03.hex_d2.Def_NRR_Geometry_ConvexBody_PlanarPerimeterContinuity
import Definitions.hex_e6.hex_2c.Def_NRR_AreaPerimeter
set_option autoImplicit true
open NRR
open scoped RealInnerProductSpace
open NRR NRR.Geometry NRR.Geometry.ConvexBody

theorem NRR.Geometry.ConvexBody.perimeter_mono {K L : ConvexBody Plane} (h : (K : Set Plane) ⊆ (L : Set Plane)) :
    K.perimeter ≤ L.perimeter := by sorry

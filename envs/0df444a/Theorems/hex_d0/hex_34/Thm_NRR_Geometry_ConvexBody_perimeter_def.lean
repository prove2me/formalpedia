-- Prove2me | Theorems.hex_d0.hex_34.Thm_NRR_Geometry_ConvexBody_perimeter_def
-- name    : NRR.Geometry.ConvexBody.perimeter_def
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:15:59.300783+00:00
-- url     : https://prove2.me/theorems/d034267f-a98f-5e99-95e9-3cfa98b94ab2
-- title:
--   Convex Body: perimeter def
-- statement:
--   Definitional unfolding of `perimeter`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/AreaPerimeter.lean#L30-L31
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/AreaPerimeter.lean#L30-L31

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

theorem NRR.Geometry.ConvexBody.perimeter_def (K : ConvexBody Plane) :
    K.perimeter = NRR.Geometry.planarPerimeter K := by sorry

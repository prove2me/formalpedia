-- Prove2me | Theorems.hex_4c.hex_9e.Thm_NRR_Geometry_ConvexBody_convexOn_supportFn
-- name    : NRR.Geometry.ConvexBody.convexOn_supportFn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:16:52.094193+00:00
-- url     : https://prove2.me/theorems/4c9e9391-75bf-56a9-aeb8-d6f51a77819c
-- title:
--   Convex Body: convex On support Fn
-- statement:
--   The support function is convex in the direction `u`
--   (from positive homogeneity and subadditivity).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/SupportFunction.lean#L55-L61
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/SupportFunction.lean#L55-L61

import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Definitions.hex_4b.hex_91.Def_NRR_Geometry_ConvexBody_SupportFunctionContinuity
import Definitions.hex_24.hex_82.Def_NRR_Geometry_ConvexBody_SupportFunctionTransform
import Definitions.hex_eb.hex_b5.Def_NRR_Geometry_ConvexBody_Width
import Definitions.hex_76.hex_ca.Def_NRR_Geometry_ConvexBody_WidthContinuity
import Definitions.hex_a2.hex_6f.Def_NRR_Geometry_ConvexBody_WidthIdentities
import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
import Definitions.hex_b3.hex_49.Def_NRR_SupportFunction
set_option autoImplicit true
open scoped RealInnerProductSpace
open NRR NRR.Geometry NRR.Geometry.ConvexBody

theorem NRR.Geometry.ConvexBody.convexOn_supportFn (K : ConvexBody Plane) :
    ConvexOn ℝ Set.univ K.supportFn := by sorry

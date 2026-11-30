-- Prove2me | Theorems.hex_b8.hex_80.Thm_NRR_Geometry_ConvexBody_supportFn_add_le
-- name    : NRR.Geometry.ConvexBody.supportFn_add_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:09:51.099803+00:00
-- url     : https://prove2.me/theorems/b8800e62-6e26-5653-9b29-a85b5701bc7b
-- title:
--   Convex Body: support Fn add le
-- statement:
--   Subadditivity of the support function.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/SupportFunction.lean#L49-L51
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/SupportFunction.lean#L49-L51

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

theorem NRR.Geometry.ConvexBody.supportFn_add_le (K : ConvexBody Plane) (u v : Plane) :
    K.supportFn (u + v) ≤ K.supportFn u + K.supportFn v := by sorry

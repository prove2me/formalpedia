-- Prove2me | Theorems.hex_5d.hex_03.Thm_NRR_Geometry_ConvexBody_exists_supportFn_eq
-- name    : NRR.Geometry.ConvexBody.exists_supportFn_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:14:45.106241+00:00
-- url     : https://prove2.me/theorems/5d030891-2b1d-5d0c-9e6a-05fb1251e298
-- title:
--   Convex Body: exists support Fn eq
-- statement:
--   The supremum defining `supportFn` is attained on the compact body.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/SupportFunction.lean#L38-L41
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/SupportFunction.lean#L38-L41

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

theorem NRR.Geometry.ConvexBody.exists_supportFn_eq (K : ConvexBody Plane) (u : Plane) :
    ∃ x ∈ (K : Set Plane), K.supportFn u = ⟪x, u⟫ := by sorry

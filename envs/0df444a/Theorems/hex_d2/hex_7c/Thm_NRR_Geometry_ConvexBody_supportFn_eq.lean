-- Prove2me | Theorems.hex_d2.hex_7c.Thm_NRR_Geometry_ConvexBody_supportFn_eq
-- name    : NRR.Geometry.ConvexBody.supportFn_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:12:42.799375+00:00
-- url     : https://prove2.me/theorems/d27cbb88-9622-5dc2-9df6-faa010f4b437
-- title:
--   Convex Body: support Fn eq
-- statement:
--   Unfolding lemma for the `supportFn` alias.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/SupportFunction.lean#L30-L31
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/SupportFunction.lean#L30-L31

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

theorem NRR.Geometry.ConvexBody.supportFn_eq (K : ConvexBody Plane) (u : Plane) :
    K.supportFn u = supportFunction K u := by sorry

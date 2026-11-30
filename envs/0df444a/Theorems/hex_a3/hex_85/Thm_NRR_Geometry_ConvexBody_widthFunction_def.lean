-- Prove2me | Theorems.hex_a3.hex_85.Thm_NRR_Geometry_ConvexBody_widthFunction_def
-- name    : NRR.Geometry.ConvexBody.widthFunction_def
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:51:52.081177+00:00
-- url     : https://prove2.me/theorems/a38501d9-b563-56f2-94cb-3c280e0a7d4e
-- title:
--   Convex Body: width Function def
-- statement:
--   Unfolding lemma for the width function.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Width.lean#L46-L48
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Width.lean#L46-L48

import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Definitions.hex_eb.hex_b5.Def_NRR_Geometry_ConvexBody_Width
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem NRR.Geometry.ConvexBody.widthFunction_def (K : ConvexBody E) (u : E) :
    widthFunction K u = supportFunction K u + supportFunction K (-u) := by sorry

attribute [defeq] NRR.Geometry.ConvexBody.widthFunction_def

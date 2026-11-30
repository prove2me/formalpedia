-- Prove2me | Theorems.hex_b8.hex_3d.Thm_NRR_Geometry_ConvexBody_continuousAt_widthFunction
-- name    : NRR.Geometry.ConvexBody.continuousAt_widthFunction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:13:33.590806+00:00
-- url     : https://prove2.me/theorems/b83d09c8-85f7-582b-9cf9-d39de58be125
-- title:
--   Convex Body: continuous At width Function
-- statement:
--   **Continuity at a point.**
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/WidthContinuity.lean#L48-L51
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/WidthContinuity.lean#L48-L51

import Definitions.hex_eb.hex_b5.Def_NRR_Geometry_ConvexBody_Width
import Definitions.hex_4b.hex_91.Def_NRR_Geometry_ConvexBody_SupportFunctionContinuity
import Definitions.hex_76.hex_ca.Def_NRR_Geometry_ConvexBody_WidthContinuity
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem NRR.Geometry.ConvexBody.continuousAt_widthFunction
    (K : ConvexBody E) (u : E) :
    ContinuousAt (fun v : E => widthFunction K v) u := by sorry

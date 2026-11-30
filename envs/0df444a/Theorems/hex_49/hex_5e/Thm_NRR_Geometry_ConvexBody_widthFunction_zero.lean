-- Prove2me | Theorems.hex_49.hex_5e.Thm_NRR_Geometry_ConvexBody_widthFunction_zero
-- name    : NRR.Geometry.ConvexBody.widthFunction_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:52:25.886341+00:00
-- url     : https://prove2.me/theorems/495e9841-34e2-49bd-88dc-4bec0b5c8c38
-- title:
--   Convex Body: width Function zero
-- statement:
--   **Zero direction.** The width function vanishes in the zero direction.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Width.lean#L57-L59
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Width.lean#L57-L59

import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Definitions.hex_eb.hex_b5.Def_NRR_Geometry_ConvexBody_Width
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem NRR.Geometry.ConvexBody.widthFunction_zero (K : ConvexBody E) :
    widthFunction K 0 = 0 := by sorry

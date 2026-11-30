-- Prove2me | Theorems.hex_61.hex_b9.Thm_NRR_Geometry_ConvexBody_supportFunction_zero_direction
-- name    : NRR.Geometry.ConvexBody.supportFunction_zero_direction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:31:23.642515+00:00
-- url     : https://prove2.me/theorems/61b9cbda-2491-4436-8f9f-ded6bc907104
-- title:
--   Convex Body: support Function zero direction
-- statement:
--   **Zero direction.** The support function in the zero direction is zero.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunction.lean#L107-L113
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunction.lean#L107-L113

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem NRR.Geometry.ConvexBody.supportFunction_zero_direction (K : ConvexBody E) :
    supportFunction K 0 = 0 := by sorry

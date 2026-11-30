-- Prove2me | Theorems.hex_c3.hex_b5.Thm_NRR_Geometry_ConvexBody_exists_supportPoint
-- name    : NRR.Geometry.ConvexBody.exists_supportPoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:31:57.260652+00:00
-- url     : https://prove2.me/theorems/c3b55ee7-d088-5baf-9f07-f195bcb55477
-- title:
--   Convex Body: exists support Point
-- statement:
--   **Existence of a support point.** For every direction `u` there is a point of `K` at which the
--   inner product equals the support function; equivalently, the supremum is attained.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunction.lean#L73-L76
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunction.lean#L73-L76

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem NRR.Geometry.ConvexBody.exists_supportPoint (K : ConvexBody E) (u : E) :
    ∃ x ∈ (K : Set E), (inner ℝ x u : ℝ) = supportFunction K u := by sorry

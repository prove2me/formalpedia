-- Prove2me | Theorems.hex_aa.hex_b6.Thm_NRR_Geometry_ConvexBody_isClosed
-- name    : NRR.Geometry.ConvexBody.isClosed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:04:08.938184+00:00
-- url     : https://prove2.me/theorems/aab62e20-7493-5e55-a393-1d0e488c8d4f
-- title:
--   Convex Body: is Closed
-- statement:
--   A convex body is closed (compact in a Hausdorff space).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Topology.lean#L59-L61
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Topology.lean#L59-L61

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [TopologicalSpace E] [T2Space E] [AddCommMonoid E] [Module ℝ E]

theorem NRR.Geometry.ConvexBody.isClosed (K : ConvexBody E) :
    IsClosed (K : Set E) := by sorry

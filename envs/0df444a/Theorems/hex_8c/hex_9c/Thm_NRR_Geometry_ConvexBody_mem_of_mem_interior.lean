-- Prove2me | Theorems.hex_8c.hex_9c.Thm_NRR_Geometry_ConvexBody_mem_of_mem_interior
-- name    : NRR.Geometry.ConvexBody.mem_of_mem_interior
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:54:16.275606+00:00
-- url     : https://prove2.me/theorems/8c9cc8a0-8f97-5350-94f7-c52879b46785
-- title:
--   Convex Body: mem of mem interior
-- statement:
--   A point in the interior of a convex body is a point of the body.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Topology.lean#L37-L40
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Topology.lean#L37-L40

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]

theorem NRR.Geometry.ConvexBody.mem_of_mem_interior (K : ConvexBody E) {x : E}
    (hx : x ∈ interior (K : Set E)) :
    x ∈ (K : Set E) := by sorry

-- Prove2me | Theorems.hex_90.hex_17.Thm_NRR_Geometry_ConvexBody_frontier_subset
-- name    : NRR.Geometry.ConvexBody.frontier_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:52:50.033168+00:00
-- url     : https://prove2.me/theorems/9017ee48-d3af-50dc-8f16-458319bf6ad7
-- title:
--   Convex Body: frontier subset
-- statement:
--   The frontier of a convex body is contained in the body, since it is closed.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Topology.lean#L69-L71
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Topology.lean#L69-L71

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [TopologicalSpace E] [T2Space E] [AddCommMonoid E] [Module ℝ E]

theorem NRR.Geometry.ConvexBody.frontier_subset (K : ConvexBody E) :
    frontier (K : Set E) ⊆ (K : Set E) := by sorry

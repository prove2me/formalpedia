-- Prove2me | Theorems.hex_8c.hex_d6.Thm_NRR_Geometry_ConvexBody_exists_mem
-- name    : NRR.Geometry.ConvexBody.exists_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:54:43.664052+00:00
-- url     : https://prove2.me/theorems/8cd63cff-df61-56cf-b13f-a97375335ad7
-- title:
--   Convex Body: exists mem
-- statement:
--   A convex body has an element.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Topology.lean#L43-L45
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Topology.lean#L43-L45

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]

theorem NRR.Geometry.ConvexBody.exists_mem (K : ConvexBody E) :
    ∃ x : E, x ∈ (K : Set E) := by sorry

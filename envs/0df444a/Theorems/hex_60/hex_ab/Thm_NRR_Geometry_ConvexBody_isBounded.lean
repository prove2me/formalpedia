-- Prove2me | Theorems.hex_60.hex_ab.Thm_NRR_Geometry_ConvexBody_isBounded
-- name    : NRR.Geometry.ConvexBody.isBounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:32:19.284779+00:00
-- url     : https://prove2.me/theorems/60abdeff-4dcf-4e1c-96ec-b31fd02bf628
-- title:
--   Convex Body: is Bounded
-- statement:
--   A convex body is bounded (compact in a metric space).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Topology.lean#L80-L82
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Topology.lean#L80-L82

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [PseudoMetricSpace E] [AddCommMonoid E] [Module ℝ E]

theorem NRR.Geometry.ConvexBody.isBounded (K : ConvexBody E) :
    Bornology.IsBounded (K : Set E) := by sorry

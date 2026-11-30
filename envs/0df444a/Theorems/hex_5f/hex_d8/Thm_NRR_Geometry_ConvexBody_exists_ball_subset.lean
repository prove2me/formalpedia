-- Prove2me | Theorems.hex_5f.hex_d8.Thm_NRR_Geometry_ConvexBody_exists_ball_subset
-- name    : NRR.Geometry.ConvexBody.exists_ball_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:17:04.951233+00:00
-- url     : https://prove2.me/theorems/5fd8367c-a695-5bc2-9fd4-1e02fc6f2def
-- title:
--   Convex Body: exists ball subset
-- statement:
--   A convex body contains an open metric ball of positive radius.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Interior.lean#L62-L67
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Interior.lean#L62-L67

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
import Definitions.hex_a9.hex_c7.Def_NRR_Geometry_ConvexBody_Interior
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [PseudoMetricSpace E] [AddCommMonoid E] [Module ℝ E]

theorem NRR.Geometry.ConvexBody.exists_ball_subset (K : ConvexBody E) :
    ∃ x : E, ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ (K : Set E) := by sorry

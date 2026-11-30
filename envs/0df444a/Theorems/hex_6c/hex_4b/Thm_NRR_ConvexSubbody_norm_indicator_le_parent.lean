-- Prove2me | Theorems.hex_6c.hex_4b.Thm_NRR_ConvexSubbody_norm_indicator_le_parent
-- name    : NRR.ConvexSubbody.norm_indicator_le_parent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:32:33.960771+00:00
-- url     : https://prove2.me/theorems/6c4b5152-138a-5014-8fd2-277688ffb1a8
-- title:
--   Convex Subbody: norm indicator le parent
-- statement:
--   The constant parent indicator dominates every subbody indicator pointwise.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/AreaContinuity.lean#L71-L75
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/AreaContinuity.lean#L71-L75

import Mathlib
import Definitions.hex_11.hex_e5.Def_NRR_BodySpace_BoundaryNull
import Definitions.hex_c4.hex_e0.Def_NRR_BodySpace_MembershipStability
import Definitions.hex_bc.hex_98.Def_NRR_BodySpace_AreaContinuity
set_option autoImplicit true
open MeasureTheory
open Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem NRR.ConvexSubbody.norm_indicator_le_parent (C : ConvexSubbody K) (x : Plane) :
    ‖(C.body : Set Plane).indicator (fun _ => (1 : ℝ)) x‖
      ≤ (K : Set Plane).indicator (fun _ => (1 : ℝ)) x := by sorry

-- Prove2me | Theorems.hex_ad.hex_b4.Thm_NRR_ConvexSubbody_integrable_parent_indicator
-- name    : NRR.ConvexSubbody.integrable_parent_indicator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:33:21.59305+00:00
-- url     : https://prove2.me/theorems/adb47ac0-166e-54cf-b76b-58ed8d88feca
-- title:
--   Convex Subbody: integrable parent indicator
-- statement:
--   The parent indicator is integrable (the parent has finite volume).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/AreaContinuity.lean#L78-L83
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/AreaContinuity.lean#L78-L83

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

theorem NRR.ConvexSubbody.integrable_parent_indicator (K : Geometry.ConvexBody Plane) :
    Integrable (fun x => (K : Set Plane).indicator (fun _ => (1 : ℝ)) x) volume := by sorry

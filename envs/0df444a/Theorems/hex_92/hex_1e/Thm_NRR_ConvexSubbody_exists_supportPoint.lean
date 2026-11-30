-- Prove2me | Theorems.hex_92.hex_1e.Thm_NRR_ConvexSubbody_exists_supportPoint
-- name    : NRR.ConvexSubbody.exists_supportPoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:45:31.057029+00:00
-- url     : https://prove2.me/theorems/921e2222-faf2-5f49-819c-79e6471c5fc1
-- title:
--   Convex Subbody: exists support Point
-- statement:
--   **Support point.** The supremum defining `h_C(u)` is attained at some point of the carrier.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/SupportWidthContinuity.lean#L133-L142
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/SupportWidthContinuity.lean#L133-L142

import Mathlib
import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Definitions.hex_83.hex_7c.Def_NRR_BodySpace_SupportWidthContinuity
import Theorems.hex_c3.hex_b5.Thm_NRR_Geometry_ConvexBody_exists_supportPoint

set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem NRR.ConvexSubbody.exists_supportPoint (C : ConvexSubbody K) (u : Plane) :
    ∃ x ∈ (C.body : Set Plane), C.supportFunction u = (inner ℝ x u : ℝ) := by sorry

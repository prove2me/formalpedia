-- Prove2me | Theorems.hex_78.hex_cc.Thm_NRR_ConvexSubbody_inner_image_bddAbove
-- name    : NRR.ConvexSubbody.inner_image_bddAbove
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:45:08.661623+00:00
-- url     : https://prove2.me/theorems/78ccd22b-8883-5e85-baa5-3a4c2bf921cd
-- title:
--   Convex Subbody: inner image bdd Above
-- statement:
--   The image `{⟪x, u⟫ | x ∈ C}` is bounded above (the carrier is compact, hence bounded).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/SupportWidthContinuity.lean#L128-L130
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/SupportWidthContinuity.lean#L128-L130

import Mathlib
import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Definitions.hex_83.hex_7c.Def_NRR_BodySpace_SupportWidthContinuity
set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem NRR.ConvexSubbody.inner_image_bddAbove (C : ConvexSubbody K) (u : Plane) :
    BddAbove ((fun x : Plane => (inner ℝ x u : ℝ)) '' (C.body : Set Plane)) := by sorry

-- Prove2me | Theorems.hex_7c.hex_42.Thm_NRR_ConvexSubbody_widthFunction_def
-- name    : NRR.ConvexSubbody.widthFunction_def
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:45:05.038331+00:00
-- url     : https://prove2.me/theorems/7c4282dd-fecc-53dd-9e48-f82b392a6693
-- title:
--   Convex Subbody: width Function def
-- statement:
--   Unfolding lemma for the subbody width function.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/SupportWidthContinuity.lean#L164-L166
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/SupportWidthContinuity.lean#L164-L166

import Mathlib
import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Definitions.hex_83.hex_7c.Def_NRR_BodySpace_SupportWidthContinuity
import Theorems.hex_a3.hex_85.Thm_NRR_Geometry_ConvexBody_widthFunction_def
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_def


set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem NRR.ConvexSubbody.widthFunction_def (C : ConvexSubbody K) (u : Plane) :
    C.widthFunction u = C.supportFunction u + C.supportFunction (-u) := by sorry

attribute [defeq] NRR.ConvexSubbody.widthFunction_def

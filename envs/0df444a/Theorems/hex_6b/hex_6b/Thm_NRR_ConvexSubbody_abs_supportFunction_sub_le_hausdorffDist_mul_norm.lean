-- Prove2me | Theorems.hex_6b.hex_6b.Thm_NRR_ConvexSubbody_abs_supportFunction_sub_le_hausdorffDist_mul_norm
-- name    : NRR.ConvexSubbody.abs_supportFunction_sub_le_hausdorffDist_mul_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:46:14.939676+00:00
-- url     : https://prove2.me/theorems/6b6b5118-573c-52ec-8139-f0e6624a9569
-- title:
--   Convex Subbody: abs support Function sub le hausdorff Dist mul norm
-- statement:
--   **Hausdorff–Lipschitz estimate for subbodies.** The support functions of two subbodies differ
--   by at most `d_H(C, D) · ‖u‖`. Only carrier compactness and nonemptiness are used.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/SupportWidthContinuity.lean#L197-L231
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/SupportWidthContinuity.lean#L197-L231

import Mathlib
import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Definitions.hex_83.hex_7c.Def_NRR_BodySpace_SupportWidthContinuity
import Theorems.hex_61.hex_20.Thm_NRR_Geometry_ConvexBody_abs_supportFunction_sub_le_hausdorffDist_mul_norm

set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem NRR.ConvexSubbody.abs_supportFunction_sub_le_hausdorffDist_mul_norm
    (C D : ConvexSubbody K) (u : Plane) :
    |C.supportFunction u - D.supportFunction u| ≤
      Metric.hausdorffDist (C.body : Set Plane) (D.body : Set Plane) * ‖u‖ := by sorry

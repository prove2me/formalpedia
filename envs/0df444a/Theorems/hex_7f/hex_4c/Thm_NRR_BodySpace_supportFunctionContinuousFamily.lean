-- Prove2me | Theorems.hex_7f.hex_4c.Thm_NRR_BodySpace_supportFunctionContinuousFamily
-- name    : NRR.BodySpace.supportFunctionContinuousFamily
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:46:51.275051+00:00
-- url     : https://prove2.me/theorems/7f4cdaea-6688-591a-9c96-785899265d4d
-- title:
--   Body Space: support Function Continuous Family
-- statement:
--   **Support-function continuous family for positive lower area.** When `A > 0`, the solid bridge
--   `toGeometryConvexBody` yields a Hausdorff-continuous family of solid geometry bodies, so the
--   geometry support function is a `SupportFunctionContinuousFamily`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/SupportWidthContinuity.lean#L307-L312
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/SupportWidthContinuity.lean#L307-L312

import Mathlib
import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Definitions.hex_83.hex_7c.Def_NRR_BodySpace_SupportWidthContinuity
set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open NRR.Geometry
open NRR
open NRR.BodySpace
variable {K : Geometry.ConvexBody Plane} {A : ℝ}

theorem NRR.BodySpace.supportFunctionContinuousFamily
    (hA : 0 < A) :
    Geometry.ConvexBody.SupportFunctionContinuousFamily
      (fun C : BodySpace K A => C.toGeometryConvexBody hA) := by sorry

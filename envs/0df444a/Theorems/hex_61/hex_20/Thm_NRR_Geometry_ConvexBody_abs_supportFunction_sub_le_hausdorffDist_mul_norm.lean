-- Prove2me | Theorems.hex_61.hex_20.Thm_NRR_Geometry_ConvexBody_abs_supportFunction_sub_le_hausdorffDist_mul_norm
-- name    : NRR.Geometry.ConvexBody.abs_supportFunction_sub_le_hausdorffDist_mul_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:52:09.764406+00:00
-- url     : https://prove2.me/theorems/612057b3-d9cb-551b-9d4c-11082aa97aa1
-- title:
--   Convex Body: abs support Function sub le hausdorff Dist mul norm
-- statement:
--   The Convex Body construction uses the abs support Function sub le hausdorff Dist mul norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionParametric.lean#L69-L103
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionParametric.lean#L69-L103

import Definitions.hex_4b.hex_91.Def_NRR_Geometry_ConvexBody_SupportFunctionContinuity
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem NRR.Geometry.ConvexBody.abs_supportFunction_sub_le_hausdorffDist_mul_norm
    (K L : ConvexBody E) (u : E) :
    |supportFunction K u - supportFunction L u| ≤
      Metric.hausdorffDist (K : Set E) (L : Set E) * ‖u‖ := by sorry

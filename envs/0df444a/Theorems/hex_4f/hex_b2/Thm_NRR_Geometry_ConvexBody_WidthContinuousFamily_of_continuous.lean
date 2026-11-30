-- Prove2me | Theorems.hex_4f.hex_b2.Thm_NRR_Geometry_ConvexBody_WidthContinuousFamily_of_continuous
-- name    : NRR.Geometry.ConvexBody.WidthContinuousFamily.of_continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:45:08.490132+00:00
-- url     : https://prove2.me/theorems/4fb2827e-88a3-5d80-a980-2a54597b77ad
-- title:
--   Width Continuous Family: of continuous
-- statement:
--   **Body-parameter width continuity** for a Hausdorff-continuous family of solid bodies.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/SupportWidthContinuity.lean#L100-L104
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/SupportWidthContinuity.lean#L100-L104

import Mathlib
import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Definitions.hex_83.hex_7c.Def_NRR_BodySpace_SupportWidthContinuity
set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open NRR.Geometry
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem NRR.Geometry.ConvexBody.WidthContinuousFamily.of_continuous
    {α : Type*} [TopologicalSpace α] {K : α → ConvexBody E}
    (hK : Continuous K) :
    WidthContinuousFamily K := by sorry

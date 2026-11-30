-- Prove2me | Theorems.hex_7e.hex_16.Thm_NRR_Geometry_ConvexBody_supportFunction_continuous_family_on_unit_directions
-- name    : NRR.Geometry.ConvexBody.supportFunction_continuous_family_on_unit_directions
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:25:28.713235+00:00
-- url     : https://prove2.me/theorems/7e169733-6ee7-5d72-97d8-dfe722a9503a
-- title:
--   Convex Body: support Function continuous family on unit directions
-- statement:
--   **Restriction to unit directions.** The joint map restricted to the unit sphere
--   `Metric.sphere 0 1` is continuous. (the library has no bespoke sphere type; the ambient unit
--   sphere is used.)
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionParametric.lean#L153-L157
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionParametric.lean#L153-L157

import Definitions.hex_4b.hex_91.Def_NRR_Geometry_ConvexBody_SupportFunctionContinuity
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α : Type*} [TopologicalSpace α]

theorem NRR.Geometry.ConvexBody.supportFunction_continuous_family_on_unit_directions
    {K : α → ConvexBody E} (hK : SupportFunctionContinuousFamily K) :
    Continuous fun p : α × (Metric.sphere (0 : E) 1) =>
      supportFunction (K p.1) (p.2 : E) := by sorry

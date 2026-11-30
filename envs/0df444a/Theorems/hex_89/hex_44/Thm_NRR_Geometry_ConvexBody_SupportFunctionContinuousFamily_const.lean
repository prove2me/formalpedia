-- Prove2me | Theorems.hex_89.hex_44.Thm_NRR_Geometry_ConvexBody_SupportFunctionContinuousFamily_const
-- name    : NRR.Geometry.ConvexBody.SupportFunctionContinuousFamily.const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:54:17.002873+00:00
-- url     : https://prove2.me/theorems/89444498-5e6b-4874-a6d1-a489dc6ba19e
-- title:
--   Support Function Continuous Family: const
-- statement:
--   **Constant family.** A constant family is a support-function continuous family, by the project's
--   `continuous_supportFunction`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionParametric.lean#L123-L125
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionParametric.lean#L123-L125

import Definitions.hex_4b.hex_91.Def_NRR_Geometry_ConvexBody_SupportFunctionContinuity
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α : Type*} [TopologicalSpace α]

theorem NRR.Geometry.ConvexBody.SupportFunctionContinuousFamily.const (K : ConvexBody E) :
    SupportFunctionContinuousFamily (fun _ : α => K) := by sorry

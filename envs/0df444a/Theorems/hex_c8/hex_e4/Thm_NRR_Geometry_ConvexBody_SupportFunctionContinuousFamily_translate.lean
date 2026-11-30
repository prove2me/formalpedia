-- Prove2me | Theorems.hex_c8.hex_e4.Thm_NRR_Geometry_ConvexBody_SupportFunctionContinuousFamily_translate
-- name    : NRR.Geometry.ConvexBody.SupportFunctionContinuousFamily.translate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:51:59.258881+00:00
-- url     : https://prove2.me/theorems/c8e4b577-b1c1-542e-b7aa-b33aaca21b0d
-- title:
--   Support Function Continuous Family: translate
-- statement:
--   **Translated family.** Translating a continuous family by a continuous vector field keeps it a
--   support-function continuous family, using `h_{K + a}(u) = ⟪a, u⟫ + h_K(u)`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionParametric.lean#L129-L138
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionParametric.lean#L129-L138

import Definitions.hex_4b.hex_91.Def_NRR_Geometry_ConvexBody_SupportFunctionContinuity
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α : Type*} [TopologicalSpace α]

theorem NRR.Geometry.ConvexBody.SupportFunctionContinuousFamily.translate
    {K : α → ConvexBody E} (hK : SupportFunctionContinuousFamily K)
    (a : α → E) (ha : Continuous a) :
    SupportFunctionContinuousFamily (fun t => (K t).translate (a t)) := by sorry

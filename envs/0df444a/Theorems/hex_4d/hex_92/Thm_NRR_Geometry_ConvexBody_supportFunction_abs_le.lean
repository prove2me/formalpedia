-- Prove2me | Theorems.hex_4d.hex_92.Thm_NRR_Geometry_ConvexBody_supportFunction_abs_le
-- name    : NRR.Geometry.ConvexBody.supportFunction_abs_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:05:59.585777+00:00
-- url     : https://prove2.me/theorems/4d924037-f025-5e9d-9295-57470a94f8a4
-- title:
--   Convex Body: support Function abs le
-- statement:
--   **Uniform bound.** There is a constant `C ≥ 0` with `|h_K(u)| ≤ C ‖u‖` for all directions
--   `u`. This is the estimate needed for continuity/integrability of the support function.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionBasic.lean#L205-L231
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionBasic.lean#L205-L231

import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
import Definitions.hex_18.hex_d4.Def_NRR_Geometry_ConvexBody_AffineOps
import Definitions.hex_78.hex_ea.Def_NRR_Geometry_ConvexBody_LinearImage
import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem NRR.Geometry.ConvexBody.supportFunction_abs_le
    (K : ConvexBody E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : E, |supportFunction K u| ≤ C * ‖u‖ := by sorry

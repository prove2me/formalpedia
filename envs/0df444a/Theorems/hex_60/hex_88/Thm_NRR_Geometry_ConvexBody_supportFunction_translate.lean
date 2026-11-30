-- Prove2me | Theorems.hex_60.hex_88.Thm_NRR_Geometry_ConvexBody_supportFunction_translate
-- name    : NRR.Geometry.ConvexBody.supportFunction_translate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:50:13.487563+00:00
-- url     : https://prove2.me/theorems/608835db-5528-5e28-9c1a-a2710d60d24b
-- title:
--   Convex Body: support Function translate
-- statement:
--   **Translation.** `h_{K + a}(u) = ⟪a, u⟫ + h_K(u)`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionBasic.lean#L110-L129
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionBasic.lean#L110-L129

import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
import Definitions.hex_18.hex_d4.Def_NRR_Geometry_ConvexBody_AffineOps
import Definitions.hex_78.hex_ea.Def_NRR_Geometry_ConvexBody_LinearImage
import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem NRR.Geometry.ConvexBody.supportFunction_translate
    (K : ConvexBody E) (a u : E) :
    supportFunction (K.translate a) u =
      (inner ℝ a u : ℝ) + supportFunction K u := by sorry

-- Prove2me | Theorems.hex_a2.hex_46.Thm_NRR_Geometry_ConvexBody_widthFunction_imageLinearIsometryEquiv
-- name    : NRR.Geometry.ConvexBody.widthFunction_imageLinearIsometryEquiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:12:43.489352+00:00
-- url     : https://prove2.me/theorems/a246ea06-9783-5886-b6ed-05c34471e194
-- title:
--   Convex Body: width Function image Linear Isometry Equiv
-- statement:
--   **Image under a linear isometry equivalence.** `w_{eK}(u) = w_K(e⁻¹ u)`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/WidthIdentities.lean#L67-L71
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/WidthIdentities.lean#L67-L71

import Definitions.hex_eb.hex_b5.Def_NRR_Geometry_ConvexBody_Width
import Definitions.hex_24.hex_82.Def_NRR_Geometry_ConvexBody_SupportFunctionTransform
import Definitions.hex_a2.hex_6f.Def_NRR_Geometry_ConvexBody_WidthIdentities
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem NRR.Geometry.ConvexBody.widthFunction_imageLinearIsometryEquiv
    (K : ConvexBody E) (e : E ≃ₗᵢ[ℝ] F) (u : F) :
    widthFunction (K.imageLinearIsometryEquiv e) u =
      widthFunction K (e.symm u) := by sorry

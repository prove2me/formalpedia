-- Prove2me | Theorems.hex_ba.hex_60.Thm_NRR_Geometry_ConvexBody_imageLinearIsometryEquiv_carrier
-- name    : NRR.Geometry.ConvexBody.imageLinearIsometryEquiv_carrier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:44:11.53275+00:00
-- url     : https://prove2.me/theorems/ba608494-23b8-5089-b205-377eadafc08f
-- title:
--   Convex Body: image Linear Isometry Equiv carrier
-- statement:
--   The Convex Body construction uses the image Linear Isometry Equiv carrier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionTransform.lean#L136-L137
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionTransform.lean#L136-L137

import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Definitions.hex_24.hex_82.Def_NRR_Geometry_ConvexBody_SupportFunctionTransform
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem NRR.Geometry.ConvexBody.imageLinearIsometryEquiv_carrier (K : ConvexBody E) (e : E ≃ₗᵢ[ℝ] F) :
    (K.imageLinearIsometryEquiv e : Set F) = e '' (K : Set E) := by sorry

attribute [defeq] NRR.Geometry.ConvexBody.imageLinearIsometryEquiv_carrier

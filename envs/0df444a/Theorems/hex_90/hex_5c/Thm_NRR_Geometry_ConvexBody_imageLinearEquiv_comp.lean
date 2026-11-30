-- Prove2me | Theorems.hex_90.hex_5c.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_comp
-- name    : NRR.Geometry.ConvexBody.imageLinearEquiv_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:04:45.378752+00:00
-- url     : https://prove2.me/theorems/905c65ab-b613-5e01-893f-79b056e7efef
-- title:
--   Convex Body: image Linear Equiv comp
-- statement:
--   The Convex Body construction uses the image Linear Equiv comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/LinearImage.lean#L124-L129
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/LinearImage.lean#L124-L129

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_78.hex_ea.Def_NRR_Geometry_ConvexBody_LinearImage
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem NRR.Geometry.ConvexBody.imageLinearEquiv_comp (K : ConvexBody E) (e₁ : E ≃L[ℝ] F) (e₂ : F ≃L[ℝ] G) :
    (K.imageLinearEquiv e₁).imageLinearEquiv e₂ = K.imageLinearEquiv (e₁.trans e₂) := by sorry

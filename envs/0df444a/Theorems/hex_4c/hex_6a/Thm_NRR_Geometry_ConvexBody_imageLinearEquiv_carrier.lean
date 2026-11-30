-- Prove2me | Theorems.hex_4c.hex_6a.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_carrier
-- name    : NRR.Geometry.ConvexBody.imageLinearEquiv_carrier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:47:42.376679+00:00
-- url     : https://prove2.me/theorems/4c6a2565-e6f3-5081-b6bd-9e97ce836504
-- title:
--   Convex Body: image Linear Equiv carrier
-- statement:
--   The Convex Body construction uses the image Linear Equiv carrier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/LinearImage.lean#L73-L74
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/LinearImage.lean#L73-L74

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_78.hex_ea.Def_NRR_Geometry_ConvexBody_LinearImage
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem NRR.Geometry.ConvexBody.imageLinearEquiv_carrier (K : ConvexBody E) (e : E ≃L[ℝ] F) :
    ((K.imageLinearEquiv e : ConvexBody F) : Set F) = e '' (K : Set E) := by sorry

attribute [defeq] NRR.Geometry.ConvexBody.imageLinearEquiv_carrier

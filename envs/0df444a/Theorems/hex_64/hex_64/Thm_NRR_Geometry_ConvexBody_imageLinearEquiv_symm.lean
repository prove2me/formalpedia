-- Prove2me | Theorems.hex_64.hex_64.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_symm
-- name    : NRR.Geometry.ConvexBody.imageLinearEquiv_symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:49:04.060256+00:00
-- url     : https://prove2.me/theorems/64643d8f-02af-4af8-a8b1-a4b132f33305
-- title:
--   Convex Body: image Linear Equiv symm
-- statement:
--   The Convex Body construction uses the image Linear Equiv symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/LinearImage.lean#L131-L135
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/LinearImage.lean#L131-L135

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_78.hex_ea.Def_NRR_Geometry_ConvexBody_LinearImage
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem NRR.Geometry.ConvexBody.imageLinearEquiv_symm (K : ConvexBody E) (e : E ≃L[ℝ] F) :
    (K.imageLinearEquiv e).imageLinearEquiv e.symm = K := by sorry

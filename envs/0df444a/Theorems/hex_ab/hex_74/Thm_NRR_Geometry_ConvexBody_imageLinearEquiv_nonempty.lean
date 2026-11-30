-- Prove2me | Theorems.hex_ab.hex_74.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_nonempty
-- name    : NRR.Geometry.ConvexBody.imageLinearEquiv_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:00:18.061171+00:00
-- url     : https://prove2.me/theorems/ab7486be-4a53-595f-b01f-332f382fc290
-- title:
--   Convex Body: image Linear Equiv nonempty
-- statement:
--   Nonemptiness of a linear-equivalence image.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/LinearImage.lean#L110-L112
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/LinearImage.lean#L110-L112

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_78.hex_ea.Def_NRR_Geometry_ConvexBody_LinearImage
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem NRR.Geometry.ConvexBody.imageLinearEquiv_nonempty (K : ConvexBody E) (e : E ≃L[ℝ] F) :
    ((K.imageLinearEquiv e : ConvexBody F) : Set F).Nonempty := by sorry

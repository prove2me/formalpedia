-- Prove2me | Theorems.hex_cc.hex_d9.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_interior_nonempty
-- name    : NRR.Geometry.ConvexBody.imageLinearEquiv_interior_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:03:46.562687+00:00
-- url     : https://prove2.me/theorems/ccd91878-a8d7-5e31-ba22-40962fd70fbf
-- title:
--   Convex Body: image Linear Equiv interior nonempty
-- statement:
--   Nonempty interior of a linear-equivalence image.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/LinearImage.lean#L115-L117
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/LinearImage.lean#L115-L117

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_78.hex_ea.Def_NRR_Geometry_ConvexBody_LinearImage
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem NRR.Geometry.ConvexBody.imageLinearEquiv_interior_nonempty (K : ConvexBody E) (e : E ≃L[ℝ] F) :
    (interior ((K.imageLinearEquiv e : ConvexBody F) : Set F)).Nonempty := by sorry

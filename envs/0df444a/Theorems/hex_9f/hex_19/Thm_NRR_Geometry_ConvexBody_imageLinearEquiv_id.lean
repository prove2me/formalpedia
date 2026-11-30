-- Prove2me | Theorems.hex_9f.hex_19.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_id
-- name    : NRR.Geometry.ConvexBody.imageLinearEquiv_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:48:49.165362+00:00
-- url     : https://prove2.me/theorems/9f19b223-794a-42dc-930b-57893c85cf8d
-- title:
--   Convex Body: image Linear Equiv id
-- statement:
--   The Convex Body construction uses the image Linear Equiv id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/LinearImage.lean#L119-L122
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/LinearImage.lean#L119-L122

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_78.hex_ea.Def_NRR_Geometry_ConvexBody_LinearImage
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem NRR.Geometry.ConvexBody.imageLinearEquiv_id (K : ConvexBody E) :
    K.imageLinearEquiv (ContinuousLinearEquiv.refl ℝ E) = K := by sorry

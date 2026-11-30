-- Prove2me | Theorems.hex_54.hex_ae.Thm_NRR_Geometry_ConvexBody_preimageLinearEquiv_carrier
-- name    : NRR.Geometry.ConvexBody.preimageLinearEquiv_carrier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:48:05.83027+00:00
-- url     : https://prove2.me/theorems/54ae4fd0-9113-41ac-a718-27d0a9d4f6e8
-- title:
--   Convex Body: preimage Linear Equiv carrier
-- statement:
--   The Convex Body construction uses the preimage Linear Equiv carrier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/LinearImage.lean#L90-L93
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/LinearImage.lean#L90-L93

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_78.hex_ea.Def_NRR_Geometry_ConvexBody_LinearImage
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem NRR.Geometry.ConvexBody.preimageLinearEquiv_carrier (K : ConvexBody F) (e : E ≃L[ℝ] F) :
    ((K.preimageLinearEquiv e : ConvexBody E) : Set E) = e ⁻¹' (K : Set F) := by sorry

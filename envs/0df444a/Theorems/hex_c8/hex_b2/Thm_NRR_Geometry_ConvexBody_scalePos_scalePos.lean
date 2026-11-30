-- Prove2me | Theorems.hex_c8.hex_b2.Thm_NRR_Geometry_ConvexBody_scalePos_scalePos
-- name    : NRR.Geometry.ConvexBody.scalePos_scalePos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:59:38.244085+00:00
-- url     : https://prove2.me/theorems/c8b2486b-22d3-5775-933d-1429c8b92b71
-- title:
--   Convex Body: scale Pos scale Pos
-- statement:
--   The Convex Body construction uses the scale Pos scale Pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/AffineOps.lean#L123-L127
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/AffineOps.lean#L123-L127

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_18.hex_d4.Def_NRR_Geometry_ConvexBody_AffineOps
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem NRR.Geometry.ConvexBody.scalePos_scalePos (K : ConvexBody E) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (K.scalePos r hr).scalePos s hs = K.scalePos (s * r) (mul_pos hs hr) := by sorry

-- Prove2me | Theorems.hex_58.hex_c1.Thm_NRR_Geometry_ConvexBody_scalePos_one
-- name    : NRR.Geometry.ConvexBody.scalePos_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:48:48.950712+00:00
-- url     : https://prove2.me/theorems/58c1eceb-50a5-46da-b763-7d38b06a2e9b
-- title:
--   Convex Body: scale Pos one
-- statement:
--   The Convex Body construction uses the scale Pos one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/AffineOps.lean#L117-L121
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/AffineOps.lean#L117-L121

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_18.hex_d4.Def_NRR_Geometry_ConvexBody_AffineOps
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem NRR.Geometry.ConvexBody.scalePos_one (K : ConvexBody E) :
    K.scalePos 1 zero_lt_one = K := by sorry

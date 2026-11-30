-- Prove2me | Theorems.hex_d1.hex_97.Thm_NRR_Geometry_ConvexBody_scalePos_carrier
-- name    : NRR.Geometry.ConvexBody.scalePos_carrier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:49:11.291335+00:00
-- url     : https://prove2.me/theorems/d1970d19-2227-4d55-8c91-3a023a55d0af
-- title:
--   Convex Body: scale Pos carrier
-- statement:
--   The Convex Body construction uses the scale Pos carrier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/AffineOps.lean#L101-L102
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/AffineOps.lean#L101-L102

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_18.hex_d4.Def_NRR_Geometry_ConvexBody_AffineOps
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem NRR.Geometry.ConvexBody.scalePos_carrier (K : ConvexBody E) {r : ℝ} (hr : 0 < r) :
    (K.scalePos r hr : Set E) = (fun x => r • x) '' (K : Set E) := by sorry

attribute [defeq] NRR.Geometry.ConvexBody.scalePos_carrier

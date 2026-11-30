-- Prove2me | Theorems.hex_b4.hex_5c.Thm_NRR_Geometry_ConvexBody_translate_translate
-- name    : NRR.Geometry.ConvexBody.translate_translate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:59:38.035764+00:00
-- url     : https://prove2.me/theorems/b45c81f0-63e2-5427-aa7f-df45159e911d
-- title:
--   Convex Body: translate translate
-- statement:
--   The Convex Body construction uses the translate translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/AffineOps.lean#L78-L82
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/AffineOps.lean#L78-L82

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_18.hex_d4.Def_NRR_Geometry_ConvexBody_AffineOps
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem NRR.Geometry.ConvexBody.translate_translate (K : ConvexBody E) (v w : E) :
    (K.translate v).translate w = K.translate (w + v) := by sorry

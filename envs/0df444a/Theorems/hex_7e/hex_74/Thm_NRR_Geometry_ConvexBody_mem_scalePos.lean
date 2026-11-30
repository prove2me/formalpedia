-- Prove2me | Theorems.hex_7e.hex_74.Thm_NRR_Geometry_ConvexBody_mem_scalePos
-- name    : NRR.Geometry.ConvexBody.mem_scalePos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:48:30.616924+00:00
-- url     : https://prove2.me/theorems/7e74e585-0af8-5352-85e2-50d67cded999
-- title:
--   Convex Body: mem scale Pos
-- statement:
--   The Convex Body construction uses the mem scale Pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/AffineOps.lean#L104-L115
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/AffineOps.lean#L104-L115

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_18.hex_d4.Def_NRR_Geometry_ConvexBody_AffineOps
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem NRR.Geometry.ConvexBody.mem_scalePos (K : ConvexBody E) {r : ℝ} (hr : 0 < r) (x : E) :
    x ∈ (K.scalePos r hr : Set E) ↔ (r⁻¹) • x ∈ (K : Set E) := by sorry

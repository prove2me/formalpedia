-- Prove2me | Theorems.hex_bb.hex_b1.Thm_NRR_Geometry_ConvexBody_mem_cutLowerClosed
-- name    : NRR.Geometry.ConvexBody.mem_cutLowerClosed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:46:55.503186+00:00
-- url     : https://prove2.me/theorems/bbb14648-1a30-5525-ae4d-7676daebd9d5
-- title:
--   Convex Body: mem cut Lower Closed
-- statement:
--   The Convex Body construction uses the mem cut Lower Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/HalfspaceCut.lean#L152-L156
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/HalfspaceCut.lean#L152-L156

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
set_option autoImplicit true
open NRR NRR.Geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open NRR.Geometry.ConvexBody

theorem NRR.Geometry.ConvexBody.mem_cutLowerClosed
    (K : ConvexBody E) (u : E) (t : ℝ)
    (hInt : (interior ((K : Set E) ∩ lowerClosedHalfspace u t)).Nonempty) (x : E) :
    x ∈ (K.cutLowerClosed u t hInt : Set E) ↔
      x ∈ (K : Set E) ∧ inner ℝ u x ≤ t := by sorry

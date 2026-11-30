-- Prove2me | Theorems.hex_bd.hex_f8.Thm_NRR_Geometry_ConvexBody_cutAreaUpper_antitone
-- name    : NRR.Geometry.ConvexBody.cutAreaUpper_antitone
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:30:19.162718+00:00
-- url     : https://prove2.me/theorems/bdf84dfe-f2e2-52aa-95df-8216eb716345
-- title:
--   Convex Body: cut Area Upper antitone
-- statement:
--   The Convex Body construction uses the cut Area Upper antitone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/HalfSpaceCutArea.lean#L66-L74
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/HalfSpaceCutArea.lean#L66-L74

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
import Definitions.hex_78.hex_8b.Def_NRR_HalfSpaceCutArea
set_option autoImplicit true
open MeasureTheory
open scoped RealInnerProductSpace
open NRR NRR.Geometry NRR.Geometry.ConvexBody

theorem NRR.Geometry.ConvexBody.cutAreaUpper_antitone
    (K : ConvexBody Plane) (u : Plane) {a b : ℝ} (hab : a ≤ b) :
    cutAreaUpper K u b ≤ cutAreaUpper K u a := by sorry

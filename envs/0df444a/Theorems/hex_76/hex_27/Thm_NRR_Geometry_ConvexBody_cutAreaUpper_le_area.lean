-- Prove2me | Theorems.hex_76.hex_27.Thm_NRR_Geometry_ConvexBody_cutAreaUpper_le_area
-- name    : NRR.Geometry.ConvexBody.cutAreaUpper_le_area
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:30:26.400726+00:00
-- url     : https://prove2.me/theorems/76277b7c-2cf5-5fab-81aa-5965fe52226a
-- title:
--   Convex Body: cut Area Upper le area
-- statement:
--   The Convex Body construction uses the cut Area Upper le area property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/HalfSpaceCutArea.lean#L84-L88
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/HalfSpaceCutArea.lean#L84-L88

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
import Definitions.hex_78.hex_8b.Def_NRR_HalfSpaceCutArea
set_option autoImplicit true
open MeasureTheory
open scoped RealInnerProductSpace
open NRR NRR.Geometry NRR.Geometry.ConvexBody

theorem NRR.Geometry.ConvexBody.cutAreaUpper_le_area
    (K : ConvexBody Plane) (u : Plane) (c : ℝ) :
    cutAreaUpper K u c ≤ K.area := by sorry

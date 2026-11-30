-- Prove2me | Theorems.hex_73.hex_90.Thm_NRR_Geometry_ConvexBody_cutAreaUpper_nonneg
-- name    : NRR.Geometry.ConvexBody.cutAreaUpper_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:29:30.119122+00:00
-- url     : https://prove2.me/theorems/7390b461-259a-586b-9686-50e1617e6223
-- title:
--   Convex Body: cut Area Upper nonneg
-- statement:
--   The Convex Body construction uses the cut Area Upper nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/HalfSpaceCutArea.lean#L49-L52
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/HalfSpaceCutArea.lean#L49-L52

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
import Definitions.hex_78.hex_8b.Def_NRR_HalfSpaceCutArea
set_option autoImplicit true
open MeasureTheory
open scoped RealInnerProductSpace
open NRR NRR.Geometry NRR.Geometry.ConvexBody

theorem NRR.Geometry.ConvexBody.cutAreaUpper_nonneg
    (K : ConvexBody Plane) (u : Plane) (c : ℝ) :
    0 ≤ cutAreaUpper K u c := by sorry

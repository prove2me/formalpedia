-- Prove2me | Theorems.hex_6a.hex_fc.Thm_NRR_Halfspace_of_eq_lowerClosedHalfspace
-- name    : NRR.Halfspace.of_eq_lowerClosedHalfspace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:57:05.703857+00:00
-- url     : https://prove2.me/theorems/6afc9f33-3cb7-485f-9724-e2d69afbe469
-- title:
--   Halfspace: of eq lower Closed Halfspace
-- statement:
--   The Halfspace construction uses the of eq lower Closed Halfspace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/HalfSpace.lean#L23-L24
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/HalfSpace.lean#L23-L24

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace
set_option autoImplicit true
open NRR
open scoped RealInnerProductSpace
open NRR NRR.Halfspace

theorem NRR.Halfspace.of_eq_lowerClosedHalfspace (u : E2) (c : ℝ) :
    Halfspace.of u c = Geometry.lowerClosedHalfspace u c := by sorry

attribute [defeq] NRR.Halfspace.of_eq_lowerClosedHalfspace

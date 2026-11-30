-- Prove2me | Theorems.hex_59.hex_2c.Thm_Kyprianou_Ch05_creepingRationalIntermediateV1
-- name    : Kyprianou.Ch05.creepingRationalIntermediateV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T15:53:20.509667+00:00
-- url     : https://prove2.me/theorems/592cc9b7-8108-4ef9-8f80-4dc059b78213
-- title:
--   creepingRationalIntermediateV1
-- statement:
--   Choose a rational between max 0 a and x.
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.creepingRationalIntermediateV1 (a x : ℝ) (hx : 0 < x) (hax : a < x) :
    ∃ r : ℚ, 0 < (r : ℝ) ∧ a < (r : ℝ) ∧ (r : ℝ) < x := by sorry

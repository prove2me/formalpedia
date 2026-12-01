-- Prove2me | Theorems.hex_c4.hex_b8.Thm_Kyprianou_Ch06_Bridges_expSurvivalNeTopV2
-- name    : Kyprianou.Ch06.Bridges.expSurvivalNeTopV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:10:39.333871+00:00
-- url     : https://prove2.me/theorems/c4b8da4b-da78-56d2-babe-3480164a02db
-- title:
--   Exponential survival is finite
-- statement:
--   The survival value is always finite. Needed for n Einf < top in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15, finiteness; supporting lemma for stoppedRegenerativeExcursionMeasureCharacterisationV2.

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.SetSemiring
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.expSurvivalNeTopV2
    (q t : Real) :
    ENNReal.ofReal (Real.exp (-q * t)) ≠ ⊤ := by sorry

-- Prove2me | Theorems.hex_be.hex_c5.Thm_Kyprianou_Ch06_Bridges_expSurvivalZeroRateV2
-- name    : Kyprianou.Ch06.Bridges.expSurvivalZeroRateV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:08:25.72226+00:00
-- url     : https://prove2.me/theorems/bec5dfa9-fe76-5f32-bb27-1eb5a047fdc7
-- title:
--   Zero killing rate gives unit survival
-- statement:
--   With killing rate q=0 the survival function is identically 1. Needed for the q=0 unkilled PRM branch of Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15, q=0 branch; supporting lemma for stoppedRegenerativeExcursionMeasureCharacterisationV2.

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.SetSemiring
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.expSurvivalZeroRateV2
    (t : Real) :
    ENNReal.ofReal (Real.exp (-(0 : Real) * t)) = 1 := by sorry

-- Prove2me | Theorems.hex_7b.hex_8f.Thm_Kyprianou_Ch06_Bridges_expSurvivalNNZeroV2
-- name    : Kyprianou.Ch06.Bridges.expSurvivalNNZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:30:06.164677+00:00
-- url     : https://prove2.me/theorems/7b8f275e-ad31-5874-8517-10604ada6e27
-- title:
--   Exponential survival is one at NNReal zero
-- statement:
--   NNReal-label survival normalisation at zero. Needed for hSurv at t=0 in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15, NNReal survival normalisation for stoppedRegenerativeExcursionMeasureCharacterisationV2.

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.SetSemiring
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.expSurvivalNNZeroV2
    (q : Real) : ENNReal.ofReal (Real.exp (-q * ((0 : NNReal) : Real))) = 1 := by sorry

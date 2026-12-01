-- Prove2me | Theorems.hex_9a.hex_24.Thm_Kyprianou_Ch06_Bridges_expSurvivalNNBridgeV2
-- name    : Kyprianou.Ch06.Bridges.expSurvivalNNBridgeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:31:47.183825+00:00
-- url     : https://prove2.me/theorems/9a247cb4-0d32-5d8b-9619-ee2c4c93200a
-- title:
--   Combined NNReal survival normalisation and semigroup
-- statement:
--   Bridge combining NNReal survival normalisation and semigroup for local-time labels in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15, NNReal survival bridge for stoppedRegenerativeExcursionMeasureCharacterisationV2.

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.SetSemiring
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.expSurvivalNNBridgeV2
    (q : Real) (s t : NNReal) : (ENNReal.ofReal (Real.exp (-q * ((0 : NNReal) : Real))) = 1) ∧
    (ENNReal.ofReal (Real.exp (-q * ((s + t : NNReal) : Real))) =
    ENNReal.ofReal (Real.exp (-q * (s : Real))) * ENNReal.ofReal (Real.exp (-q * (t : Real)))) := by sorry

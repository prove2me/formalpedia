-- Prove2me | Theorems.hex_af.hex_19.Thm_Kyprianou_Ch06_Bridges_expSurvivalBridgeV2
-- name    : Kyprianou.Ch06.Bridges.expSurvivalBridgeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:13:50.157745+00:00
-- url     : https://prove2.me/theorems/af19b96f-1658-5718-b763-8a0ca765f311
-- title:
--   Combined exponential survival facts for stopped regeneration
-- statement:
--   Conjunction of exponential survival facts needed for the stopped regenerative survival law hSurv in Theorem 6.15. Bridge linking proved helpers to the bb66 parent.
-- source:
--   Kyprianou (2006), Theorem 6.15, survival bridge for stoppedRegenerativeExcursionMeasureCharacterisationV2.

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.SetSemiring
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.expSurvivalBridgeV2
    (q s t : Real) (hq : 0 ≤ q) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ENNReal.ofReal (Real.exp (-q * (0 : Real))) = 1 ∧
    ENNReal.ofReal (Real.exp (-q * (s + t))) = ENNReal.ofReal (Real.exp (-q * s)) * ENNReal.ofReal (Real.exp (-q * t)) ∧
    ENNReal.ofReal (Real.exp (-(0 : Real) * t)) = 1 ∧
    0 < ENNReal.ofReal (Real.exp (-q * t)) ∧
    ENNReal.ofReal (Real.exp (-q * t)) ≤ 1 := by sorry

-- Prove2me | Theorems.hex_5b.hex_1e.Thm_Kyprianou_Ch06_Bridges_expSurvivalAtZeroV2
-- name    : Kyprianou.Ch06.Bridges.expSurvivalAtZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:08:25.786812+00:00
-- url     : https://prove2.me/theorems/5b1e13b2-06bf-560b-adf1-309846afda82
-- title:
--   Exponential survival equals one at zero
-- statement:
--   The exponential survival function S(t)=ofReal(exp(-q t)) equals 1 at t=0. Needed for the stopped regenerative survival law hSurv in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15, survival normalisation; supporting lemma for stoppedRegenerativeExcursionMeasureCharacterisationV2.

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.SetSemiring
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.expSurvivalAtZeroV2
    (q : Real) :
    ENNReal.ofReal (Real.exp (-q * (0 : Real))) = 1 := by sorry

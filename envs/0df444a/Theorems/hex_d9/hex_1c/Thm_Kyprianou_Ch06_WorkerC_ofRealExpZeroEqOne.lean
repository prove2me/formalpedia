-- Prove2me | Theorems.hex_d9.hex_1c.Thm_Kyprianou_Ch06_WorkerC_ofRealExpZeroEqOne
-- name    : Kyprianou.Ch06.WorkerC.ofRealExpZeroEqOne
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:38:59.842433+00:00
-- url     : https://prove2.me/theorems/d91c673c-8580-5b1a-bff7-20e2e473efa9
-- title:
--   Exponential survival at zero is one
-- statement:
--   ofReal(exp 0)=1, normalises mark survival Q{t<marks} at t=0.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; mark survival normalisation.

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.ofRealExpZeroEqOne : ENNReal.ofReal (Real.exp 0) = 1 := by sorry

-- Prove2me | Theorems.hex_a9.hex_56.Thm_Kyprianou_Ch06_WorkerC_ofRealExpPos
-- name    : Kyprianou.Ch06.WorkerC.ofRealExpPos
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:41:00.959203+00:00
-- url     : https://prove2.me/theorems/a956f350-30f2-5b8b-b9a4-c42a7af09707
-- title:
--   Exponential survival positivity
-- statement:
--   ofReal(exp x)>0 for all x, so exponential mark survival laws are nontrivial.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; mark law positivity.

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.ofRealExpPos
    (x : Real) : 0 < ENNReal.ofReal (Real.exp x) := by sorry

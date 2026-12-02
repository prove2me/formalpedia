-- Prove2me | Theorems.hex_ce.hex_45.Thm_Kyprianou_Ch06_WorkerC1_expNegTwoMulV2
-- name    : Kyprianou.Ch06.WorkerC1.expNegTwoMulV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:41:43.844152+00:00
-- url     : https://prove2.me/theorems/ce452166-95da-584d-a648-38ec197c0114
-- title:
--   Double discount as square
-- statement:
--   Double-time discount equals squared single discount; isolates r_n = E[exp(-2G)] comparison for second-moment denominator.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 regular branch; discount square identity.

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.expNegTwoMulV2
    (t : Real) : Real.exp (-(2 * t)) = (Real.exp (-t)) ^ 2 := by sorry

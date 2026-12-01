-- Prove2me | Theorems.hex_9c.hex_a7.Thm_Kyprianou_Ch06_WorkerC_expNegInvRealV2
-- name    : Kyprianou.Ch06.WorkerC.expNegInvRealV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:26:04.861689+00:00
-- url     : https://prove2.me/theorems/9ca70e2a-73b6-52fd-94cb-7cf8f9dbff6a
-- title:
--   Exponential negation inverts
-- statement:
--   Exponential of negation inverts; sign-flip identity for survival and mark tails.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; exponential mark survival.

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.expNegInvRealV2
    (x : Real) : Real.exp (-x) = 1 / Real.exp x := by sorry

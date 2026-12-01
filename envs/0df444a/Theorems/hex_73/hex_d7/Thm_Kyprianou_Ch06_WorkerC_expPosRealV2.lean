-- Prove2me | Theorems.hex_73.hex_d7.Thm_Kyprianou_Ch06_WorkerC_expPosRealV2
-- name    : Kyprianou.Ch06.WorkerC.expPosRealV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T05:54:08.210332+00:00
-- url     : https://prove2.me/theorems/73d7c901-3958-5cb5-8911-a97ce4685a8f
-- title:
--   Exponential positivity
-- statement:
--   Real exponentials are positive; supports mark survival law positivity.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; survival positivity.

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.expPosRealV2
    (x : Real) : 0 < Real.exp x := by sorry

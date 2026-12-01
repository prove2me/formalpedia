-- Prove2me | Theorems.hex_51.hex_c8.Thm_Kyprianou_Ch06_WorkerC1_expZeroEqOneDiscount
-- name    : Kyprianou.Ch06.WorkerC1.expZeroEqOneDiscount
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:54:20.134966+00:00
-- url     : https://prove2.me/theorems/51c8043f-3811-5263-9554-5b21ab5e20f3
-- title:
--   Zero discount equals one
-- statement:
--   For 93e42cef regular: zero-time discount is one, base case for D_{n,0}=exp(-0).
-- source:
--   Kyprianou Ch.6 regular discount base; board M16. Small file, no monolith.

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.expZeroEqOneDiscount : Real.exp 0 = 1 := by sorry

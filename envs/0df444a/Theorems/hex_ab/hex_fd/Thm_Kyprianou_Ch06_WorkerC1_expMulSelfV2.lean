-- Prove2me | Theorems.hex_ab.hex_fd.Thm_Kyprianou_Ch06_WorkerC1_expMulSelfV2
-- name    : Kyprianou.Ch06.WorkerC1.expMulSelfV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:51:56.764816+00:00
-- url     : https://prove2.me/theorems/abfd9bf2-92ca-5f1e-9403-68d0ad5ee0a6
-- title:
--   Single discount squared is double discount
-- statement:
--   Product of two single discounts equals the double-time discount; converse direction of r_n comparison for second moments.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 regular branch; discount square product.

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.expMulSelfV2
    (t : Real) : Real.exp (-t) * Real.exp (-t) = Real.exp (-(2 * t)) := by sorry

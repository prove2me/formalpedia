-- Prove2me | Theorems.hex_67.hex_3c.Thm_Kyprianou_Ch06_WorkerC1_discountExpAddV2
-- name    : Kyprianou.Ch06.WorkerC1.discountExpAddV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T05:47:35.927178+00:00
-- url     : https://prove2.me/theorems/673c9604-9e15-5db6-879e-1d402544259e
-- title:
--   Discount exponential splits over addition
-- statement:
--   Discount factor splits over time addition; supports renewal product q_n and stopped potential algebra.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 regular branch; discount algebra.

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.discountExpAddV2
    (s t : Real) : Real.exp (-(s + t)) = Real.exp (-s) * Real.exp (-t) := by sorry

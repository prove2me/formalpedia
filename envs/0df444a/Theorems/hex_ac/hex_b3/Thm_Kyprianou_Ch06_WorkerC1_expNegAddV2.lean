-- Prove2me | Theorems.hex_ac.hex_b3.Thm_Kyprianou_Ch06_WorkerC1_expNegAddV2
-- name    : Kyprianou.Ch06.WorkerC1.expNegAddV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T07:10:52.017467+00:00
-- url     : https://prove2.me/theorems/acb3c10c-73a7-574b-96da-a3467758f0e4
-- title:
--   Discounted renewal exponential splits over gap sums
-- statement:
--   Discount factor over a summed gap splits into per-gap factors; renewal weight step for V_n.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 regular branch; exponential splitting for discounted contact sums.

import Mathlib.Analysis.SpecialFunctions.Exponential
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.expNegAddV2
    (a b : Real) : Real.exp (-(a + b)) = Real.exp (-a) * Real.exp (-b) := by sorry

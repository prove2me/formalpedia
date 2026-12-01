-- Prove2me | Theorems.hex_d1.hex_91.Thm_Kyprianou_Ch06_WorkerC1_expTwoMulLeOneMul
-- name    : Kyprianou.Ch06.WorkerC1.expTwoMulLeOneMul
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:40:58.908018+00:00
-- url     : https://prove2.me/theorems/d1919ac6-489a-5883-a1d6-375dacae99bb
-- title:
--   Double discount bounded by single discount
-- statement:
--   For d≥0, exp(-2d)≤exp(-d). Gives pointwise r≤q for renewal Laplace transforms, hence second-moment denominator bound.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 regular branch; renewal r_n≤q_n pointwise step.

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.expTwoMulLeOneMul
    (d : Real) (hd : 0 ≤ d) : Real.exp (-2 * d) ≤ Real.exp (-d) := by sorry

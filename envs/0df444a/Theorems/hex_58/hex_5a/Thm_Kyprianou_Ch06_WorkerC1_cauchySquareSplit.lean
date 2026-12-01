-- Prove2me | Theorems.hex_58.hex_5a.Thm_Kyprianou_Ch06_WorkerC1_cauchySquareSplit
-- name    : Kyprianou.Ch06.WorkerC1.cauchySquareSplit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:32:18.891156+00:00
-- url     : https://prove2.me/theorems/585a5997-7c8c-5d0e-8539-4bb2fe8b6de7
-- title:
--   Square-difference split for Cauchy estimate
-- statement:
--   Pointwise (a-b)^2≤2(a^2+b^2), used to reduce L2 Cauchy for V_n-V_m to second-moment bounds.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 regular branch; Cauchy algebra step.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.cauchySquareSplit
    (a b : Real) : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by sorry

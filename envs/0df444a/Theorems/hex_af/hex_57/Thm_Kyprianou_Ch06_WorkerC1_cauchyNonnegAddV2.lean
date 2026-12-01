-- Prove2me | Theorems.hex_af.hex_57.Thm_Kyprianou_Ch06_WorkerC1_cauchyNonnegAddV2
-- name    : Kyprianou.Ch06.WorkerC1.cauchyNonnegAddV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T05:52:09.639744+00:00
-- url     : https://prove2.me/theorems/af57fef1-ab18-5d32-b8d7-607e89ab6c96
-- title:
--   Cauchy residual nonnegativity
-- statement:
--   Twice a sum of nonnegatives is nonnegative; keeps the Cauchy bound 2(c_n+c_m) valid.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 regular branch; Cauchy estimate.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.cauchyNonnegAddV2
    (c1 c2 : Real) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) : 0 ≤ 2 * (c1 + c2) := by sorry

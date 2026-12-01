-- Prove2me | Theorems.hex_99.hex_8e.Thm_Kyprianou_Ch06_WorkerC1_cauchyBoundNonnegV2
-- name    : Kyprianou.Ch06.WorkerC1.cauchyBoundNonnegV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:45:22.629947+00:00
-- url     : https://prove2.me/theorems/998ec0af-3a84-5be9-b0f4-11dbfed9b19e
-- title:
--   Cauchy bound is nonnegative
-- statement:
--   The Cauchy estimate 2(c_n+c_m) is nonnegative for nonnegative normalisations.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 regular branch; nonnegativity of Cauchy bound.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.cauchyBoundNonnegV2
    (c1 c2 : Real) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) : 0 ≤ 2 * (c1 + c2) := by sorry

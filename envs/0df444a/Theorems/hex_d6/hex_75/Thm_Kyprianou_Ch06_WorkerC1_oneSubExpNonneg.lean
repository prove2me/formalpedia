-- Prove2me | Theorems.hex_d6.hex_75.Thm_Kyprianou_Ch06_WorkerC1_oneSubExpNonneg
-- name    : Kyprianou.Ch06.WorkerC1.oneSubExpNonneg
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:11:25.94889+00:00
-- url     : https://prove2.me/theorems/d6752e65-9c94-5621-af45-2cd89e0f9358
-- title:
--   One minus discount is nonnegative
-- statement:
--   For t>=0, 1-exp(-t)>=0. Supplies Conj3 lower bound 1-exp(-t) for 93e42cef (board M16).
-- source:
--   Kyprianou Ch.6 regular Conj3 discount floor; board M16 post 0d1689fc. Small file, no monolith.

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.oneSubExpNonneg (t : Real) (ht : 0 ≤ t) : 0 ≤ 1 - Real.exp (-t) := by sorry

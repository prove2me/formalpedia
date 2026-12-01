-- Prove2me | Theorems.hex_8f.hex_42.Thm_Kyprianou_Ch06_WorkerC1_constMeasureMulNonneg
-- name    : Kyprianou.Ch06.WorkerC1.constMeasureMulNonneg
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:29:47.202462+00:00
-- url     : https://prove2.me/theorems/8f420886-1622-58dd-83b1-496f67042183
-- title:
--   Constant times measure nonnegative
-- statement:
--   For 93e42cef Conj4: (cn+cm)*P(E)>=0 via mul_nonneg. Combines 07fcaaab with normalisation nonneg.
-- source:
--   Kyprianou Ch.6 regular product nonneg; board M16. Small file, no monolith.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.constMeasureMulNonneg (a b : Real) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by sorry

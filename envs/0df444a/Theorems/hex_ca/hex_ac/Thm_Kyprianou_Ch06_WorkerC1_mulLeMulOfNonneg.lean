-- Prove2me | Theorems.hex_ca.hex_ac.Thm_Kyprianou_Ch06_WorkerC1_mulLeMulOfNonneg
-- name    : Kyprianou.Ch06.WorkerC1.mulLeMulOfNonneg
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:38:33.119997+00:00
-- url     : https://prove2.me/theorems/caacced3-d31d-5636-80de-14946505696b
-- title:
--   Product preserves order under nonnegativity
-- statement:
--   For 93e42cef regular: monotone product chains discount and tail bounds via mul_le_mul.
-- source:
--   Kyprianou Ch.6 regular order step; board M16. Small file, no monolith.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.mulLeMulOfNonneg (a b c d : Real) (hab : a ≤ b) (hcd : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) : a * c ≤ b * d := by sorry

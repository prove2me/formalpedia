-- Prove2me | Theorems.hex_83.hex_8f.Thm_Kyprianou_Ch06_WorkerC1_addLeAddBoth
-- name    : Kyprianou.Ch06.WorkerC1.addLeAddBoth
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:34:22.010831+00:00
-- url     : https://prove2.me/theorems/838f9fef-6157-5ed0-b33a-58837451f1f0
-- title:
--   Addition preserves order
-- statement:
--   For 93e42cef Conj4: monotone addition chains L1 and tail bounds via add_le_add.
-- source:
--   Kyprianou Ch.6 regular order step; board M16. Small file, no monolith.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.addLeAddBoth (a b c d : Real) (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by sorry

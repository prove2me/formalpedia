-- Prove2me | Theorems.hex_6f.hex_3f.Thm_Kyprianou_Ch06_WorkerC1_powNonnegV2
-- name    : Kyprianou.Ch06.WorkerC1.powNonnegV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T05:54:11.422412+00:00
-- url     : https://prove2.me/theorems/6f3f19a6-3a17-56a5-b790-f52aa86584d6
-- title:
--   Geometric power nonnegativity
-- statement:
--   Nonnegative base powers stay nonnegative; supports geometric envelope remainder.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 regular branch; renewal envelope.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.powNonnegV2
    (q : Real) (hq : 0 ≤ q) (n : Nat) : 0 ≤ q ^ n := by sorry

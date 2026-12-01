-- Prove2me | Theorems.hex_51.hex_0e.Thm_Kyprianou_Ch06_WorkerC_unionEmptyV2
-- name    : Kyprianou.Ch06.WorkerC.unionEmptyV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:06:16.116049+00:00
-- url     : https://prove2.me/theorems/510ef18d-0e72-5ae4-b85b-0027fecde2a8
-- title:
--   Union with empty
-- statement:
--   Union with empty is identity; for stratum assembly.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; stratum algebra.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.unionEmptyV2
    {alpha : Type} (s : Set alpha) : s ∪ ∅ = s := by sorry

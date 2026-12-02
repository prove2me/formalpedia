-- Prove2me | Theorems.hex_bf.hex_f8.Thm_Kyprianou_Ch06_WorkerC_ncardSingletonV2
-- name    : Kyprianou.Ch06.WorkerC.ncardSingletonV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:56:53.220707+00:00
-- url     : https://prove2.me/theorems/bff83b84-6ac8-5b44-acce-b70519364c3f
-- title:
--   Singleton ncard is one
-- statement:
--   Ncard of a singleton contact set is one; base counting step for N_t correspondence.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; contact counting base.

import Mathlib.Data.Set.Card
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.ncardSingletonV2
    (a : Nat) : Set.ncard ({a} : Set Nat) = 1 := by sorry

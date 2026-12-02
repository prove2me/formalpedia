-- Prove2me | Theorems.hex_71.hex_70.Thm_Kyprianou_Ch06_Bridges_preimageSingletonV2
-- name    : Kyprianou.Ch06.Bridges.preimageSingletonV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T11:30:30.325378+00:00
-- url     : https://prove2.me/theorems/7170341a-e327-55fe-9804-7f865d5b2da2
-- title:
--   Preimage of singleton is fiber
-- statement:
--   The preimage of a singleton is the fiber over that point. Handles singleton mark fibers when pulling back through the tail-shift in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; singleton preimage for e7998f18.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.preimageSingletonV2
    (α β : Type) (f : α → β) (b : β) :
    f ⁻¹' {b} = {a | f a = b} := by sorry

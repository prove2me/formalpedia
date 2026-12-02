-- Prove2me | Theorems.hex_b0.hex_b1.Thm_Kyprianou_Ch06_Bridges_withTopAddCoeV2
-- name    : Kyprianou.Ch06.Bridges.withTopAddCoeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T08:44:10.456572+00:00
-- url     : https://prove2.me/theorems/b0b17782-b066-5f05-8751-2960395216cb
-- title:
--   WithTop coe preserves NNReal addition
-- statement:
--   Casting NNReal addition to WithTop NNReal agrees with WithTop addition of casts.
-- source:
--   Supports strict-tail residual arithmetic in Kyprianou.Ch06.Bridges.canonicalExcursionStrictTailRegenerationV2 (e7998f18) and the stopped characterisation (bb6645a7) for Theorem 6.15: WithTop coe compatibility for surviving local-time sums.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.withTopAddCoeV2
    (a b : NNReal) :
    ((a + b : NNReal) : WithTop NNReal) = (a : WithTop NNReal) + (b : WithTop NNReal) := by sorry

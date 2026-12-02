-- Prove2me | Theorems.hex_8c.hex_55.Thm_Kyprianou_Ch06_Bridges_withTopCoeZeroV2
-- name    : Kyprianou.Ch06.Bridges.withTopCoeZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T08:46:01.987079+00:00
-- url     : https://prove2.me/theorems/8c5501c5-8578-58f3-8a60-b15391c5d859
-- title:
--   WithTop coe preserves NNReal zero
-- statement:
--   Casting NNReal zero to WithTop NNReal equals WithTop zero.
-- source:
--   Supports zero-level prior/tail handling in Kyprianou.Ch06.Bridges.canonicalExcursionStrictTailRegenerationV2 (e7998f18) for Theorem 6.15: zero local-time baseline for surviving configuration.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.withTopCoeZeroV2 : ((0 : NNReal) : WithTop NNReal) = 0 := by sorry

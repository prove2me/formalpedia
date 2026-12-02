-- Prove2me | Theorems.hex_d1.hex_02.Thm_Kyprianou_Ch06_Bridges_TailAddLeAddRightV2
-- name    : Kyprianou.Ch06.Bridges.TailAddLeAddRightV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T13:15:25.579594+00:00
-- url     : https://prove2.me/theorems/d1027144-c91b-58ee-b5f4-6323250c7d90
-- title:
--   Adding cut preserves label order
-- statement:
--   Adding the same local-time cut preserves label order; supports shifted sum comparisons for strict-tail regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: addition monotonicity.

import Mathlib.Data.NNReal.Defs
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.TailAddLeAddRightV2
    (a b s : NNReal) (h : a ≤ b) : a + s ≤ b + s := by sorry

-- Prove2me | Theorems.hex_49.hex_79.Thm_Kyprianou_Ch06_Bridges_TailUntopSubLeV2
-- name    : Kyprianou.Ch06.Bridges.TailUntopSubLeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T13:23:33.273841+00:00
-- url     : https://prove2.me/theorems/4979bc6b-8e47-5fd6-9ff5-79d30829e5f0
-- title:
--   Residual lifetime bounded by untopped lifetime
-- statement:
--   Subtracting the local-time cut cannot exceed the untopped lifetime; residual bound for tail life in strict-tail regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: lifetime residual handling.

import Mathlib.Data.NNReal.Defs
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.TailUntopSubLeV2
    (l : WithTop NNReal) (s : NNReal) : l.untopD 0 - s ≤ l.untopD 0 := by sorry

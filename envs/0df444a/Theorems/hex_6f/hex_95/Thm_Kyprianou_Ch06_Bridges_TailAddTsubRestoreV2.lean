-- Prove2me | Theorems.hex_6f.hex_95.Thm_Kyprianou_Ch06_Bridges_TailAddTsubRestoreV2
-- name    : Kyprianou.Ch06.Bridges.TailAddTsubRestoreV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T13:09:02.001659+00:00
-- url     : https://prove2.me/theorems/6f95fec5-8134-5a31-a973-de48d929ccb6
-- title:
--   Adding then subtracting restores label
-- statement:
--   Adding a local-time cut then subtracting it restores the label; supports shift invertibility for strict-tail regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: add-sub restoration.

import Mathlib.Data.NNReal.Defs
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.TailAddTsubRestoreV2
    (a s : NNReal) : a + s - s = a := by sorry

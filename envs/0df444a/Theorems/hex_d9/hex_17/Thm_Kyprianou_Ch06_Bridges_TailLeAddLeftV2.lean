-- Prove2me | Theorems.hex_d9.hex_17.Thm_Kyprianou_Ch06_Bridges_TailLeAddLeftV2
-- name    : Kyprianou.Ch06.Bridges.TailLeAddLeftV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T13:13:38.233662+00:00
-- url     : https://prove2.me/theorems/d917eb09-7457-497d-bbd2-c65642f5197c
-- title:
--   Cut lies below shifted sum
-- statement:
--   The local-time cut lies below the shifted sum; supports tail-shift lower bounds for strict-tail regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: cut lower bound.

import Mathlib.Data.NNReal.Defs
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.TailLeAddLeftV2
    (a s : NNReal) : s ≤ a + s := by sorry

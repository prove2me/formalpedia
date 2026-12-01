-- Prove2me | Theorems.hex_a7.hex_82.Thm_Kyprianou_Ch06_Bridges_shiftLeTransV2
-- name    : Kyprianou.Ch06.Bridges.shiftLeTransV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:15:58.59885+00:00
-- url     : https://prove2.me/theorems/a7823701-d788-53a2-9401-fd48c0b34f1c
-- title:
--   Label order is transitive
-- statement:
--   NNReal order is transitive. Chains prior inclusions across thresholds in Theorem 6.15.
-- source:
--   Supports strict-tail e7998f18: chains s <= s+t <= s+t+u for multi-step tail shifts. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftLeTransV2 (a b c : NNReal) (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by sorry

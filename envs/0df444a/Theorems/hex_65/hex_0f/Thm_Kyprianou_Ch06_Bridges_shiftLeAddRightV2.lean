-- Prove2me | Theorems.hex_65.hex_0f.Thm_Kyprianou_Ch06_Bridges_shiftLeAddRightV2
-- name    : Kyprianou.Ch06.Bridges.shiftLeAddRightV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:15:58.485493+00:00
-- url     : https://prove2.me/theorems/650fc1a9-cccb-5d8d-8ff8-920a959e02c0
-- title:
--   Suffix does not exceed sum
-- statement:
--   An NNReal suffix t is at most s + t. Gives survival monotonicity for suffix side in Theorem 6.15.
-- source:
--   Supports survivingAddMono and stopped law 6687b750: t <= s + t for symmetric survival. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftLeAddRightV2 (s t : NNReal) : t ≤ s + t := by sorry

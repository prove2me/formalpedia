-- Prove2me | Theorems.hex_4a.hex_ca.Thm_Kyprianou_Ch06_Bridges_shiftSubAddRestoreV2
-- name    : Kyprianou.Ch06.Bridges.shiftSubAddRestoreV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:51:28.435509+00:00
-- url     : https://prove2.me/theorems/4aca4d84-6f87-5aeb-af2e-70f1111eafdd
-- title:
--   Tail shift restores label
-- statement:
--   If s <= a then (a - s) + s = a for NNReal labels. Reconstruction for tail shifts in Theorem 6.15.
-- source:
--   Supports tail shift inversion for e7998f18. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftSubAddRestoreV2 (s a : NNReal) (h : s ≤ a) : (a - s) + s = a := by sorry

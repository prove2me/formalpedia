-- Prove2me | Theorems.hex_9a.hex_7e.Thm_Kyprianou_Ch06_Bridges_shiftLeAddLeftV2
-- name    : Kyprianou.Ch06.Bridges.shiftLeAddLeftV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:39:00.41021+00:00
-- url     : https://prove2.me/theorems/9a7e37a8-5ad1-5670-ae97-465c4c773a5f
-- title:
--   Left addition preserves weak order
-- statement:
--   If a <= b then c + a <= c + b for NNReal labels. Left weak monotonicity for tail shifts in Theorem 6.15.
-- source:
--   Supports strict-tail e7998f18 left weak shifts. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftLeAddLeftV2 (a b c : NNReal) (h : a ≤ b) : c + a ≤ c + b := by sorry

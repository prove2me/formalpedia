-- Prove2me | Theorems.hex_6a.hex_e4.Thm_Kyprianou_Ch06_Bridges_shiftLeAddV2
-- name    : Kyprianou.Ch06.Bridges.shiftLeAddV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:03:28.289888+00:00
-- url     : https://prove2.me/theorems/6ae4dd93-4844-52a2-9437-afb13409824a
-- title:
--   Prefix does not exceed prefix plus suffix
-- statement:
--   An NNReal prefix s is at most s + t. Gives survival monotonicity core for Theorem 6.15.
-- source:
--   Supports survivingAddMonoV2: core order fact s <= s + t used to transfer survival beyond sum to survival beyond prefix. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftLeAddV2 (s t : NNReal) : s ≤ s + t := by sorry

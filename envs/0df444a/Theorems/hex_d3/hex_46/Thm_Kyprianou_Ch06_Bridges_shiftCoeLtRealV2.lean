-- Prove2me | Theorems.hex_d3.hex_46.Thm_Kyprianou_Ch06_Bridges_shiftCoeLtRealV2
-- name    : Kyprianou.Ch06.Bridges.shiftCoeLtRealV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:41:30.658161+00:00
-- url     : https://prove2.me/theorems/d346a6c9-c830-50e5-8651-b9f71b99b687
-- title:
--   NNReal coe to Real preserves strict order
-- statement:
--   If a < b then (a : Real) < (b : Real) for NNReal labels. Strict coe monotonicity for survival exponentials in Theorem 6.15.
-- source:
--   Supports strict survival comparisons for e7998f18. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftCoeLtRealV2 (a b : NNReal) (h : a < b) : (a : Real) < (b : Real) := by sorry

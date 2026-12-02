-- Prove2me | Theorems.hex_8f.hex_6e.Thm_Kyprianou_Ch06_Bridges_ProdTailShiftPosPointV2
-- name    : Kyprianou.Ch06.Bridges.ProdTailShiftPosPointV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T12:43:50.006044+00:00
-- url     : https://prove2.me/theorems/8f6ec0cf-17df-523c-b8d1-3dc2c90305e3
-- title:
--   Strict tail shift is pointwise positive
-- statement:
--   Above a strict local-time cut, the shifted label stays positive; pointwise version supporting the shifted tail configuration for strict-tail regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: pointwise positivity.

import Mathlib.Data.NNReal.Defs
open Set
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ProdTailShiftPosPointV2
    (E : Type) (s : NNReal) (a : NNReal × E) (h : s < a.1) : 0 < a.1 - s := by sorry

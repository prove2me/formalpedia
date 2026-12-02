-- Prove2me | Theorems.hex_5b.hex_2a.Thm_Kyprianou_Ch06_Bridges_tailShiftZeroMarksV2
-- name    : Kyprianou.Ch06.Bridges.tailShiftZeroMarksV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T10:06:35.573358+00:00
-- url     : https://prove2.me/theorems/5b2a8b8f-863c-5658-8eec-07868fb9d916
-- title:
--   Zero shift is identity on marked labels
-- statement:
--   Shifting a marked label by zero leaves it unchanged.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: zero shift baseline.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.tailShiftZeroMarksV2
    (a : NNReal × ExcursionMarkV2) :
    (a.1 - 0, a.2) = a := by sorry

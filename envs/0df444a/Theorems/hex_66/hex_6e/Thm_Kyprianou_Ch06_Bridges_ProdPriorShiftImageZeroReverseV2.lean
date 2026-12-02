-- Prove2me | Theorems.hex_66.hex_6e.Thm_Kyprianou_Ch06_Bridges_ProdPriorShiftImageZeroReverseV2
-- name    : Kyprianou.Ch06.Bridges.ProdPriorShiftImageZeroReverseV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T13:32:32.368774+00:00
-- url     : https://prove2.me/theorems/666ee786-b9c6-5614-ab60-b96b5e951e73
-- title:
--   Zero reached from prior shift
-- statement:
--   Every zero label is hit by shifting a prior label; reverse inclusion completing prior collapse in strict-cut regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: prior collapse surjectivity.

import Mathlib.Data.NNReal.Defs
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ProdPriorShiftImageZeroReverseV2
    (E : Type) (s : NNReal) :
    {b : NNReal × E | b.1 = 0} ⊆ Set.image (fun a : NNReal × E => (a.1 - s, a.2)) {a | a.1 ≤ s} := by sorry

-- Prove2me | Theorems.hex_79.hex_0a.Thm_Kyprianou_Ch06_Bridges_ProdPriorShiftImageZeroV2
-- name    : Kyprianou.Ch06.Bridges.ProdPriorShiftImageZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T13:31:05.17216+00:00
-- url     : https://prove2.me/theorems/790a781b-71bc-536f-9134-e357e5c850b6
-- title:
--   Prior shift collapses to zero
-- statement:
--   Shifting prior labels down by s collapses them to zero; contrasts tail image positivity in strict-cut regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: prior collapse vs tail positivity.

import Mathlib.Data.NNReal.Defs
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ProdPriorShiftImageZeroV2
    (E : Type) (s : NNReal) :
    Set.image (fun a : NNReal × E => (a.1 - s, a.2)) {a | a.1 ≤ s} ⊆ {b : NNReal × E | b.1 = 0} := by sorry

-- Prove2me | Theorems.hex_9d.hex_84.Thm_Kyprianou_Ch06_Bridges_survivalEventMeasurableV2
-- name    : Kyprianou.Ch06.Bridges.survivalEventMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T00:06:45.765932+00:00
-- url     : https://prove2.me/theorems/9d846027-706f-5bd3-a123-5b446e598701
-- title:
--   Survival event is measurable from life measurability
-- statement:
--   If total local-time life is measurable, the survival event {s < life} is measurable as preimage of Ioi s. Isolates survival measurability used in strict-tail regeneration for Theorem 6.15 part 1.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Small pure-measurability step; prior/tail factorization and final assembly remain in parent. Corrected resubmission after FAILED narrowing: preserve full Mathlib for WithTop instance.

import Mathlib
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.survivalEventMeasurableV2
    {Omega : Type} [MeasurableSpace Omega]
    (life : Omega → WithTop NNReal)
    (hLife : Measurable life)
    (s : NNReal) :
    MeasurableSet {w | (s : WithTop NNReal) < life w} := by sorry

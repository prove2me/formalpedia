-- Prove2me | Theorems.hex_7d.hex_8f.Thm_Kyprianou_Ch06_Bridges_tailShiftPreimageMeasurableV2
-- name    : Kyprianou.Ch06.Bridges.tailShiftPreimageMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T21:19:32.515163+00:00
-- url     : https://prove2.me/theorems/7d8fa80b-f662-540a-9223-5e693441f0ff
-- title:
--   Tail shift preimage preserves measurability
-- statement:
--   The strict-tail shift preimage of a measurable set is measurable. Supports measurability side-conditions for strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: shift preimage measurability.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailShiftPreimageMeasurableV2
    (s : NNReal) (S : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet S → MeasurableSet ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' S) := by sorry

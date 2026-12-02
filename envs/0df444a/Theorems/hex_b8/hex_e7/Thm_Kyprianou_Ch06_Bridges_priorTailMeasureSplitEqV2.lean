-- Prove2me | Theorems.hex_b8.hex_e7.Thm_Kyprianou_Ch06_Bridges_priorTailMeasureSplitEqV2
-- name    : Kyprianou.Ch06.Bridges.priorTailMeasureSplitEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T20:55:35.518159+00:00
-- url     : https://prove2.me/theorems/b8e7696a-bc84-5d18-b9af-81be1f473c1b
-- title:
--   Prior-tail measure split
-- statement:
--   A finite-measure set splits as the sum of its prior and strict-tail intersections at level s. Supports finite-additivity for strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: prior-tail split.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorTailMeasureSplitEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (S : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet S → (mu S = mu (S ∩ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) + mu (S ∩ {a : NNReal × ExcursionMarkV2 | s < a.1})) := by sorry

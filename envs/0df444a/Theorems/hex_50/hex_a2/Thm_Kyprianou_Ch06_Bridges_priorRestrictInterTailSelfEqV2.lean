-- Prove2me | Theorems.hex_50.hex_a2.Thm_Kyprianou_Ch06_Bridges_priorRestrictInterTailSelfEqV2
-- name    : Kyprianou.Ch06.Bridges.priorRestrictInterTailSelfEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T22:43:21.855154+00:00
-- url     : https://prove2.me/theorems/50a2ee36-fc28-538d-a969-6f25727cd689
-- title:
--   Prior restriction of inter with tail set vanishes
-- statement:
--   Inter of any measurable set with the strict-tail label set has zero mass under the prior restriction, by disjointness. Sub-obligation of strict-tail regeneration.
-- source:
--   Kyprianou (2006), Theorem 6.15; strict-tail regeneration part 1 plan 793778fa. Zero-fiber absorb for prior restrict.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorRestrictInterTailSelfEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (A : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet A → ((mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) (A ∩ {a : NNReal × ExcursionMarkV2 | s < a.1}) = 0) := by sorry

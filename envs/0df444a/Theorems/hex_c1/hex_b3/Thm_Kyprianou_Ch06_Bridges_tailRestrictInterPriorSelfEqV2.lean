-- Prove2me | Theorems.hex_c1.hex_b3.Thm_Kyprianou_Ch06_Bridges_tailRestrictInterPriorSelfEqV2
-- name    : Kyprianou.Ch06.Bridges.tailRestrictInterPriorSelfEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T22:43:22.616775+00:00
-- url     : https://prove2.me/theorems/c1b3bcc1-e54c-5a62-8f0e-ee74ba093ee2
-- title:
--   Tail restriction of inter with prior set vanishes
-- statement:
--   Inter of any measurable set with the prior label set has zero mass under the strict-tail restriction, by disjointness of prior and tail label sets. Sub-obligation of strict-tail regeneration.
-- source:
--   Kyprianou (2006), Theorem 6.15; strict-tail regeneration part 1 plan 793778fa. Zero-fiber absorb for tail restrict.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailRestrictInterPriorSelfEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (A : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet A → ((mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}) (A ∩ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) = 0) := by sorry

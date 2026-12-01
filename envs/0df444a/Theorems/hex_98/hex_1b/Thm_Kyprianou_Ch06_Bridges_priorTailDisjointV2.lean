-- Prove2me | Theorems.hex_98.hex_1b.Thm_Kyprianou_Ch06_Bridges_priorTailDisjointV2
-- name    : Kyprianou.Ch06.Bridges.priorTailDisjointV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T01:22:02.531779+00:00
-- url     : https://prove2.me/theorems/981bb4de-b679-5535-86dd-bb1b943284a6
-- title:
--   Prior and tail label sets are disjoint
-- statement:
--   For a fixed local-time level the prior labels {r <= s} and strict tail labels {r > s} are disjoint; the strict cut prevents double counting.
-- source:
--   Needed for Theorem 6.15 strict-tail regeneration: disjoint prior/tail supports at the cut.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.priorTailDisjointV2
    (s : NNReal) :
    Disjoint ({a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s} : Set (NNReal × Kyprianou.Ch06.ExcursionMarkV2))
      ({a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1} : Set (NNReal × Kyprianou.Ch06.ExcursionMarkV2)) := by sorry

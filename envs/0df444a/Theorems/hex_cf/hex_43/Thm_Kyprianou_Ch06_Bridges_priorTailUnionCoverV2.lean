-- Prove2me | Theorems.hex_cf.hex_43.Thm_Kyprianou_Ch06_Bridges_priorTailUnionCoverV2
-- name    : Kyprianou.Ch06.Bridges.priorTailUnionCoverV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T01:00:44.471121+00:00
-- url     : https://prove2.me/theorems/cf43a72d-b450-5c0f-a56a-1ec8e81bdc29
-- title:
--   Prior and tail label sets cover all labels
-- statement:
--   Every excursion label is either prior (r<=s) or strict tail (r>s); the two label sets cover the whole mark space.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof strategy; prior/tail label dichotomy for canonical excursion split, parent e7998f18-0818-5f67-b047-547b64287644.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.priorTailUnionCoverV2 (s : NNReal) : ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} : Set (NNReal × ExcursionMarkV2)) ∪ ({a : NNReal × ExcursionMarkV2 | s < a.1} : Set (NNReal × ExcursionMarkV2)) = Set.univ := by sorry

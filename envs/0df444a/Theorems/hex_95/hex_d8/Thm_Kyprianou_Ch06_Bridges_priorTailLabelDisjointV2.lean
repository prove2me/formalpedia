-- Prove2me | Theorems.hex_95.hex_d8.Thm_Kyprianou_Ch06_Bridges_priorTailLabelDisjointV2
-- name    : Kyprianou.Ch06.Bridges.priorTailLabelDisjointV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T00:57:35.842156+00:00
-- url     : https://prove2.me/theorems/95d82fbb-f85b-5e76-9695-73549da31814
-- title:
--   Prior and tail label sets are disjoint
-- statement:
--   For a local-time label s, the prior label set {r <= s} and the strict tail label set {r > s} in the excursion-mark product are disjoint; an excursion exactly at s belongs to the past.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof strategy; strict cut r<=s vs r>s for canonical excursion prior/tail split, parent e7998f18-0818-5f67-b047-547b64287644.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.priorTailLabelDisjointV2 (s : NNReal) : Disjoint ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} : Set (NNReal × ExcursionMarkV2)) ({a : NNReal × ExcursionMarkV2 | s < a.1} : Set (NNReal × ExcursionMarkV2)) := by sorry

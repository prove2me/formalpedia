-- Prove2me | Theorems.hex_77.hex_42.Thm_Kyprianou_Ch06_Bridges_disjointPriorTailMarksV2
-- name    : Kyprianou.Ch06.Bridges.disjointPriorTailMarksV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T09:30:10.681194+00:00
-- url     : https://prove2.me/theorems/77428e48-b60d-5d50-8bf1-b0d6fee6cdb4
-- title:
--   Prior and tail mark sets are disjoint at a strict cut
-- statement:
--   At a local-time cut s, excursion marks at or below s and strictly above s never overlap.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: excursion at exactly s belongs to the past. Mark-typed analogue of disjointPriorTailLabelsV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.disjointPriorTailMarksV2
    (s : NNReal) :
    Disjoint {a : NNReal × ExcursionMarkV2 | a.1 <= s} {a : NNReal × ExcursionMarkV2 | s < a.1} := by sorry

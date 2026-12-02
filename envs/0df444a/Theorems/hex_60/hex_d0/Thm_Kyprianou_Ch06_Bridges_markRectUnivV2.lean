-- Prove2me | Theorems.hex_60.hex_d0.Thm_Kyprianou_Ch06_Bridges_markRectUnivV2
-- name    : Kyprianou.Ch06.Bridges.markRectUnivV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T10:26:55.519529+00:00
-- url     : https://prove2.me/theorems/60d07671-12a9-5e84-8b33-a3d681ba58ab
-- title:
--   Full marked rectangle is the whole product space
-- statement:
--   The marked rectangle over the full label set and full mark set is the whole product space. Base case for exhausting the mark space by finite-intensity rectangles in stopped-measure construction.
-- source:
--   Kyprianou (2006), Theorem 6.15, pp. 155-157; stopped-measure part 2 (child bb6645a7): exhaustion base.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.markRectUnivV2 :
    ({a : NNReal × ExcursionMarkV2 | a.1 ∈ (Set.univ : Set NNReal) ∧ a.2 ∈ (Set.univ : Set ExcursionMarkV2)} = Set.univ) := by sorry

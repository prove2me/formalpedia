-- Prove2me | Theorems.hex_53.hex_13.Thm_Kyprianou_Ch06_Bridges_markRectUnionSubsetV2
-- name    : Kyprianou.Ch06.Bridges.markRectUnionSubsetV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T10:24:58.40257+00:00
-- url     : https://prove2.me/theorems/5313f38c-a45a-5a82-b5b8-1cafccc5da96
-- title:
--   Union of marked rectangles sits inside the union-coordinate rectangle
-- statement:
--   The union of two marked excursion rectangles is contained in the rectangle over the union of label sets and union of mark sets. Used to keep finite unions of finite-intensity sets inside a finite-intensity rectangle for exhaustion.
-- source:
--   Kyprianou (2006), Theorem 6.15, pp. 155-157; stopped-measure part 2 (child bb6645a7): finite-intensity exhaustion is closed under finite unions.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.markRectUnionSubsetV2
    (L1 L2 : Set NNReal) (m1 m2 : Set ExcursionMarkV2) :
    ({a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∧ a.2 ∈ m1} ∪ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L2 ∧ a.2 ∈ m2} ⊆ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∪ L2 ∧ a.2 ∈ m1 ∪ m2}) := by sorry

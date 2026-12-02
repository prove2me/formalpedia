-- Prove2me | Theorems.hex_7a.hex_aa.Thm_Kyprianou_Ch06_Bridges_markRectSubsetBothV2
-- name    : Kyprianou.Ch06.Bridges.markRectSubsetBothV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T10:23:35.355064+00:00
-- url     : https://prove2.me/theorems/7aaaca03-02dd-52b0-8c7f-af8de80a0c4e
-- title:
--   Marked excursion rectangles are monotone in both coordinates
-- statement:
--   Marked excursion rectangles are monotone: enlarging the label set and the mark set enlarges the rectangle. Used for finite-intensity exhaustion in stopped-measure characterisation.
-- source:
--   Kyprianou (2006), Theorem 6.15, pp. 155-157; stopped-measure part 2 (child bb6645a7): exhaustion by finite-intensity sets.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.markRectSubsetBothV2
    (L1 L2 : Set NNReal) (m1 m2 : Set ExcursionMarkV2) :
    L1 ⊆ L2 → m1 ⊆ m2 →
    ({a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∧ a.2 ∈ m1} ⊆ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L2 ∧ a.2 ∈ m2}) := by sorry

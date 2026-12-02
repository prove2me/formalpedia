-- Prove2me | Theorems.hex_cd.hex_75.Thm_Kyprianou_Ch06_Bridges_markRectMonoLabelsV2
-- name    : Kyprianou.Ch06.Bridges.markRectMonoLabelsV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T10:03:49.272182+00:00
-- url     : https://prove2.me/theorems/cd75ffdd-515a-57dd-8d2d-b059e9c137f4
-- title:
--   Marked rectangles are monotone in labels
-- statement:
--   Enlarging the label set enlarges the marked rectangle.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; exhaustion step 0287c802 for bb6645a7: monotone rectangles support increasing unions.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.markRectMonoLabelsV2
    (L1 L2 : Set NNReal) (m : Set ExcursionMarkV2) (h : L1 ⊆ L2) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∧ a.2 ∈ m} ⊆
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L2 ∧ a.2 ∈ m} := by sorry

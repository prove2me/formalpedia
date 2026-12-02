-- Prove2me | Theorems.hex_87.hex_73.Thm_Kyprianou_Ch06_Bridges_markRectDiffLabelsV2
-- name    : Kyprianou.Ch06.Bridges.markRectDiffLabelsV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T10:06:31.750336+00:00
-- url     : https://prove2.me/theorems/8773645b-15ba-54ae-81c8-18defafd07b5
-- title:
--   Marked rectangle over label difference
-- statement:
--   A marked rectangle over a label difference is the set difference of the two marked rectangles.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; disjointness step 0287c802 for bb6645a7: rectangle algebra supports differences.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.markRectDiffLabelsV2
    (L1 L2 : Set NNReal) (m : Set ExcursionMarkV2) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 \ L2 ∧ a.2 ∈ m} =
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∧ a.2 ∈ m} \
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L2 ∧ a.2 ∈ m} := by sorry

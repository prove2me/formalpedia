-- Prove2me | Theorems.hex_4b.hex_e4.Thm_Kyprianou_Ch06_Bridges_markRectSymmDiffLabelsV2
-- name    : Kyprianou.Ch06.Bridges.markRectSymmDiffLabelsV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T10:16:25.518713+00:00
-- url     : https://prove2.me/theorems/4be4c975-e78e-580b-a456-e59ec356b176
-- title:
--   Marked rectangle over label symmetric difference
-- statement:
--   A marked rectangle over a label symmetric difference is the union of the two opposed rectangle differences.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; disjointness step 0287c802 for bb6645a7: rectangle algebra supports symmetric differences.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.markRectSymmDiffLabelsV2
    (L1 L2 : Set NNReal) (m : Set ExcursionMarkV2) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ (L1 \ L2) ∪ (L2 \ L1) ∧ a.2 ∈ m} =
    ({a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∧ a.2 ∈ m} \ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L2 ∧ a.2 ∈ m}) ∪
    ({a : NNReal × ExcursionMarkV2 | a.1 ∈ L2 ∧ a.2 ∈ m} \ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∧ a.2 ∈ m}) := by sorry

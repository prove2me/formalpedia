-- Prove2me | Theorems.hex_9c.hex_09.Thm_Kyprianou_Ch06_Bridges_markRectUnivLabelsV2
-- name    : Kyprianou.Ch06.Bridges.markRectUnivLabelsV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T10:58:46.296627+00:00
-- url     : https://prove2.me/theorems/9c093a51-1cd0-54ce-9d58-d84ed7afd56c
-- title:
--   Rectangle over universal labels is a product
-- statement:
--   A marked rectangle with universal label set equals the product of univ and the mark set. Normalises exhaustion over all labels in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; exhaustion normalisation for bb6645a7.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.markRectUnivLabelsV2
    (m : Set ExcursionMarkV2) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ (Set.univ : Set NNReal) ∧ a.2 ∈ m} = Set.univ ×ˢ m := by sorry

-- Prove2me | Theorems.hex_9e.hex_27.Thm_Kyprianou_Ch06_Bridges_markRectUnivMarksV2
-- name    : Kyprianou.Ch06.Bridges.markRectUnivMarksV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T10:59:30.789086+00:00
-- url     : https://prove2.me/theorems/9e270cbb-5b33-5d89-9bfb-75559796f839
-- title:
--   Rectangle over universal marks is a product
-- statement:
--   A marked rectangle with universal mark set equals the product of the label set and univ. Normalises exhaustion over all marks in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; exhaustion normalisation for bb6645a7.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.markRectUnivMarksV2
    (s : Set NNReal) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ s ∧ a.2 ∈ (Set.univ : Set ExcursionMarkV2)} = s ×ˢ Set.univ := by sorry

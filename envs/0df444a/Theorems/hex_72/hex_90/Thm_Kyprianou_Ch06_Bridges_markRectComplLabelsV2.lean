-- Prove2me | Theorems.hex_72.hex_90.Thm_Kyprianou_Ch06_Bridges_markRectComplLabelsV2
-- name    : Kyprianou.Ch06.Bridges.markRectComplLabelsV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T10:11:01.66752+00:00
-- url     : https://prove2.me/theorems/72904469-c2bd-57b5-ac5d-64cecef4d605
-- title:
--   Marked rectangle over label complement
-- statement:
--   A marked rectangle over a label complement is the difference of the mark cylinder and the marked rectangle.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; complement step for 0287c802 for bb6645a7: rectangle algebra supports complements for the generating pi-system.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.markRectComplLabelsV2
    (L : Set NNReal) (m : Set ExcursionMarkV2) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∉ L ∧ a.2 ∈ m} =
    {a : NNReal × ExcursionMarkV2 | a.2 ∈ m} \
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L ∧ a.2 ∈ m} := by sorry

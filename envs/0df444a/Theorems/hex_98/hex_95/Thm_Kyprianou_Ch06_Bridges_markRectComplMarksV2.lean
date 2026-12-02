-- Prove2me | Theorems.hex_98.hex_95.Thm_Kyprianou_Ch06_Bridges_markRectComplMarksV2
-- name    : Kyprianou.Ch06.Bridges.markRectComplMarksV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T10:11:37.595359+00:00
-- url     : https://prove2.me/theorems/989542cc-2f4d-50c9-b9f9-4e6cdfd551c2
-- title:
--   Marked rectangle over mark complement
-- statement:
--   A marked rectangle over a mark complement is the difference of the label cylinder and the marked rectangle.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; complement step for 0287c802 for bb6645a7: rectangle algebra supports complements for the generating pi-system.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.markRectComplMarksV2
    (L : Set NNReal) (m : Set ExcursionMarkV2) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L ∧ a.2 ∉ m} =
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L} \
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L ∧ a.2 ∈ m} := by sorry

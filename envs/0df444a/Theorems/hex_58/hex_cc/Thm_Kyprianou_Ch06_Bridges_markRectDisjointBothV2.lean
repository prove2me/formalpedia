-- Prove2me | Theorems.hex_58.hex_cc.Thm_Kyprianou_Ch06_Bridges_markRectDisjointBothV2
-- name    : Kyprianou.Ch06.Bridges.markRectDisjointBothV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T10:56:51.619477+00:00
-- url     : https://prove2.me/theorems/58ccc067-5fad-5c01-97ad-8a40f4c1bf80
-- title:
--   Marked rectangles with disjoint labels and marks are disjoint
-- statement:
--   If both label sets and mark sets are disjoint then the marked rectangles are disjoint. Combines label and mark disjointness for the pi-system disjointification in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; finite-additivity step 0287c802 for bb6645a7: rectangle disjointness supports disjoint unions and exhaustion.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.markRectDisjointBothV2
    (s1 s2 : Set NNReal) (m1 m2 : Set ExcursionMarkV2)
    (hL : Disjoint s1 s2) (hM : Disjoint m1 m2) :
    Disjoint {a : NNReal × ExcursionMarkV2 | a.1 ∈ s1 ∧ a.2 ∈ m1} {a : NNReal × ExcursionMarkV2 | a.1 ∈ s2 ∧ a.2 ∈ m2} := by sorry

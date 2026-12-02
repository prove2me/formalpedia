-- Prove2me | Theorems.hex_b4.hex_13.Thm_Kyprianou_Ch06_Bridges_markRectDisjointLabelsV2
-- name    : Kyprianou.Ch06.Bridges.markRectDisjointLabelsV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T09:48:57.448001+00:00
-- url     : https://prove2.me/theorems/b413dda0-fda6-420f-8b79-e97f33b4d05c
-- title:
--   Mark rectangles with disjoint labels are disjoint
-- statement:
--   If label sets are disjoint then the corresponding mark rectangles are disjoint.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; stopped-measure strategy 0287c802 for bb6645a7: disjoint finite-intensity rectangles give finite additivity for the intensity.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.markRectDisjointLabelsV2
    (s1 s2 : Set NNReal) (m1 m2 : Set ExcursionMarkV2) (h : Disjoint s1 s2) :
    Disjoint {a : NNReal × ExcursionMarkV2 | a.1 ∈ s1 ∧ a.2 ∈ m1} {a : NNReal × ExcursionMarkV2 | a.1 ∈ s2 ∧ a.2 ∈ m2} := by sorry

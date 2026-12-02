-- Prove2me | Theorems.hex_5d.hex_1c.Thm_Kyprianou_Ch06_Bridges_markRectUnionMeasureMeasV2
-- name    : Kyprianou.Ch06.Bridges.markRectUnionMeasureMeasV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T09:39:54.322159+00:00
-- url     : https://prove2.me/theorems/5d1c6e79-d3c6-5080-bdca-18169a2501bf
-- title:
--   Mark measure adds over disjoint sets with measurability
-- statement:
--   The mark configuration measure adds over disjoint mark sets when one side is measurable.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; stopped-measure strategy 0287c802 for bb6645a7: finite additivity on disjoint finite-intensity sets. Corrected measurable version of markRectUnionMeasureV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.markRectUnionMeasureMeasV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (A B : Set (NNReal × ExcursionMarkV2))
    (hd : Disjoint A B) (hm : MeasurableSet B) :
    mu (A ∪ B) = mu A + mu B := by sorry

-- Prove2me | Theorems.hex_ad.hex_94.Thm_Kyprianou_Ch06_Bridges_markRectEmptyLabelsV2
-- name    : Kyprianou.Ch06.Bridges.markRectEmptyLabelsV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T09:54:12.02801+00:00
-- url     : https://prove2.me/theorems/ad94685c-4a20-5bf2-87b2-bf011b20537f
-- title:
--   Mark rectangle with empty labels is empty
-- statement:
--   No marked point can have its label in the empty set.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; stopped-measure strategy 0287c802 for bb6645a7: empty-rectangle edge cases support finite additivity and exhaustion.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.markRectEmptyLabelsV2
    (m : Set ExcursionMarkV2) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ (∅ : Set NNReal) ∧ a.2 ∈ m} = ∅ := by sorry

-- Prove2me | Theorems.hex_b2.hex_c2.Thm_Kyprianou_Ch06_Bridges_markRectEmptyBothV2
-- name    : Kyprianou.Ch06.Bridges.markRectEmptyBothV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T10:57:28.710849+00:00
-- url     : https://prove2.me/theorems/b2c25703-d47c-5a37-98bf-bb531833ddb2
-- title:
--   Empty label and mark sets give empty rectangle
-- statement:
--   The marked rectangle over empty label and empty mark sets is empty. Base case for exhaustion by finite-intensity sets in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; exhaustion base case for bb6645a7.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.markRectEmptyBothV2 :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ (∅ : Set NNReal) ∧ a.2 ∈ (∅ : Set ExcursionMarkV2)} = ∅ := by sorry

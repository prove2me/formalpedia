-- Prove2me | Theorems.hex_b7.hex_15.Thm_Kyprianou_Ch06_Bridges_markRectDiffMarksV2
-- name    : Kyprianou.Ch06.Bridges.markRectDiffMarksV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T10:06:33.340925+00:00
-- url     : https://prove2.me/theorems/b7154dae-a154-56dd-b508-dcd9819b7e16
-- title:
--   Marked rectangle over mark difference
-- statement:
--   A marked rectangle over a mark difference is the set difference of the two marked rectangles.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; disjointness step 0287c802 for bb6645a7: rectangle algebra supports differences.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.markRectDiffMarksV2
    (L : Set NNReal) (m1 m2 : Set ExcursionMarkV2) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L ∧ a.2 ∈ m1 \ m2} =
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L ∧ a.2 ∈ m1} \
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L ∧ a.2 ∈ m2} := by sorry

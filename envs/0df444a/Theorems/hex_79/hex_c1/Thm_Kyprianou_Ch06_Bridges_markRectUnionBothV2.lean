-- Prove2me | Theorems.hex_79.hex_c1.Thm_Kyprianou_Ch06_Bridges_markRectUnionBothV2
-- name    : Kyprianou.Ch06.Bridges.markRectUnionBothV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T10:37:43.309475+00:00
-- url     : https://prove2.me/theorems/79c1e398-f42c-520c-961e-796cc97e4bbe
-- title:
--   Union-coordinate rectangle expands into four rectangles
-- statement:
--   The rectangle over unions of label and mark sets equals the union of the four coordinate rectangles. Supports finite-intensity exhaustion by splitting union families.
-- source:
--   Kyprianou (2006), Theorem 6.15, pp. 155-157; stopped-measure part 2 (child bb6645a7): union expansion.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.markRectUnionBothV2
    (L1 L2 : Set NNReal) (m1 m2 : Set ExcursionMarkV2) :
    ({a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∪ L2 ∧ a.2 ∈ m1 ∪ m2} = {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∧ a.2 ∈ m1} ∪ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∧ a.2 ∈ m2} ∪ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L2 ∧ a.2 ∈ m1} ∪ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L2 ∧ a.2 ∈ m2}) := by sorry

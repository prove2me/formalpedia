-- Prove2me | Theorems.hex_85.hex_19.Thm_Kyprianou_Ch06_Bridges_markRectSymmDiffSubsetV2
-- name    : Kyprianou.Ch06.Bridges.markRectSymmDiffSubsetV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T10:34:58.163555+00:00
-- url     : https://prove2.me/theorems/8519b342-0e00-571e-a1bf-246e7f1f6d09
-- title:
--   Symmetric difference of marked rectangles sits inside the union-coordinate rectangle
-- statement:
--   The symmetric difference of two marked rectangles is contained in the rectangle over the unions. Supports symmetric closure for generating families.
-- source:
--   Kyprianou (2006), Theorem 6.15, pp. 155-157; stopped-measure part 2 (child bb6645a7): symmetric closure.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.markRectSymmDiffSubsetV2
    (L1 L2 : Set NNReal) (m1 m2 : Set ExcursionMarkV2) :
    (({a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∧ a.2 ∈ m1} \ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L2 ∧ a.2 ∈ m2}) ∪ ({a : NNReal × ExcursionMarkV2 | a.1 ∈ L2 ∧ a.2 ∈ m2} \ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∧ a.2 ∈ m1}) ⊆ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∪ L2 ∧ a.2 ∈ m1 ∪ m2}) := by sorry

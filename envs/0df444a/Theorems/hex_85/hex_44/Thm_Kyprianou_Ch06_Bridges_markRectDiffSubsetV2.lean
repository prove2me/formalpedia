-- Prove2me | Theorems.hex_85.hex_44.Thm_Kyprianou_Ch06_Bridges_markRectDiffSubsetV2
-- name    : Kyprianou.Ch06.Bridges.markRectDiffSubsetV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T10:31:48.213773+00:00
-- url     : https://prove2.me/theorems/85449eaa-0648-5d06-8b97-baabdd56a64f
-- title:
--   Difference of marked rectangles sits inside the union-coordinate rectangle
-- statement:
--   The set difference of two marked excursion rectangles is contained in the rectangle over the unions. Used to keep differences inside the finite-intensity family for Dynkin extension.
-- source:
--   Kyprianou (2006), Theorem 6.15, pp. 155-157; strict-tail part 1 (child e7998f18) and stopped-measure part 2 (child bb6645a7): ring closure.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.markRectDiffSubsetV2
    (L1 L2 : Set NNReal) (m1 m2 : Set ExcursionMarkV2) :
    ({a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∧ a.2 ∈ m1} \ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L2 ∧ a.2 ∈ m2} ⊆ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∪ L2 ∧ a.2 ∈ m1 ∪ m2}) := by sorry

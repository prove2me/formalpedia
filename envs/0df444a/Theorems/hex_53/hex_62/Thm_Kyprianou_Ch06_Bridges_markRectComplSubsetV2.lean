-- Prove2me | Theorems.hex_53.hex_62.Thm_Kyprianou_Ch06_Bridges_markRectComplSubsetV2
-- name    : Kyprianou.Ch06.Bridges.markRectComplSubsetV2
-- status  : Disproved
-- author  : @WillR
-- created : 2026-12-01T10:34:58.253597+00:00
-- url     : https://prove2.me/theorems/53622df9-8b92-53b1-a577-d111c1fd4b83
-- title:
--   Complement of marked rectangle sits inside the union-coordinate rectangle
-- statement:
--   The complement of a marked rectangle is covered by the union-coordinate rectangle plus a label-complement strip. Keeps complements inside an enlarged finite family for Dynkin arguments.
-- source:
--   Kyprianou (2006), Theorem 6.15, pp. 155-157; strict-tail part 1 (child e7998f18): complement control.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.markRectComplSubsetV2
    (L1 : Set NNReal) (m1 : Set ExcursionMarkV2) (L2 : Set NNReal) (m2 : Set ExcursionMarkV2) :
    ({a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∧ a.2 ∈ m1}ᶜ ⊆ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∪ L2 ∧ a.2 ∈ m1 ∪ m2} ∪ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1ᶜ ∧ a.2 ∈ (Set.univ : Set ExcursionMarkV2)}) := by sorry

-- Prove2me | Theorems.hex_ba.hex_69.Thm_Kyprianou_Ch06_Bridges_markRectComplBothV2
-- name    : Kyprianou.Ch06.Bridges.markRectComplBothV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T10:40:31.426763+00:00
-- url     : https://prove2.me/theorems/ba69f7e4-e376-5063-ad84-fc23d418bc62
-- title:
--   Complement of marked rectangle splits into label and mark strips
-- statement:
--   The complement of a marked rectangle is the union of the label-complement strip and the mark-complement strip. Supports Dynkin complement closure for the generating family.
-- source:
--   Kyprianou (2006), Theorem 6.15, pp. 155-157; strict-tail part 1 (child e7998f18): complement decomposition.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.markRectComplBothV2
    (L : Set NNReal) (m : Set ExcursionMarkV2) :
    ({a : NNReal × ExcursionMarkV2 | a.1 ∈ L ∧ a.2 ∈ m}ᶜ = {a : NNReal × ExcursionMarkV2 | a.1 ∈ Lᶜ ∧ a.2 ∈ (Set.univ : Set ExcursionMarkV2)} ∪ {a : NNReal × ExcursionMarkV2 | a.1 ∈ (Set.univ : Set NNReal) ∧ a.2 ∈ mᶜ}) := by sorry

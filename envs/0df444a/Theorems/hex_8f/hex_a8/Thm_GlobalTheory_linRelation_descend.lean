-- Prove2me | Theorems.hex_8f.hex_a8.Thm_GlobalTheory_linRelation_descend
-- name    : GlobalTheory.linRelation_descend
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:33:08.454185+00:00
-- url     : https://prove2.me/theorems/8fa81082-3274-56c7-8a88-dba59527386c
-- title:
--   Global Theory: lin Relation descend
-- statement:
--   The Global Theory construction uses the lin Relation descend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLinearRelationDescendBaseField.lean#L5-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLinearRelationDescendBaseField.lean#L5-L29

import Mathlib
import Definitions.hex_68.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLinearRelationDescendBaseField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.linRelation_descend : ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (ι : Type) [Fintype ι]
    (V : Set (ι → K)) (c : ι → Ω), c ≠ 0 → (∀ v ∈ V, ∑ s, c s * algebraMap K Ω (v s) = 0) →
    ∃ d : ι → K, d ≠ 0 ∧ ∀ v ∈ V, ∑ s, d s * v s = 0 := by sorry

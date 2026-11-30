-- Prove2me | Theorems.hex_be.hex_83.Thm_GroundTheory_Automorphic_AutomorphicForm_exists_finset_eval_eq_zero
-- name    : GroundTheory.Automorphic.AutomorphicForm.exists_finset_eval_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:19:12.852301+00:00
-- url     : https://prove2.me/theorems/be833c85-9237-559c-84c7-95f9aa43b515
-- title:
--   Automorphic Form: exists finset eval eq zero
-- statement:
--   The Automorphic Form construction uses the exists finset eval eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Uniform.lean#L15-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Uniform.lean#L15-L50

import Mathlib
import Definitions.hex_aa.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_HasModerateGrowthZero
import Definitions.hex_6f.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Uniform
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
set_option linter.unusedSectionVars false

theorem GroundTheory.Automorphic.AutomorphicForm.exists_finset_eval_eq_zero {X : Type*} (W : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ W] :
    ∃ S : Finset X, ∀ w ∈ W, (∀ x ∈ S, w x = 0) → w = 0 := by sorry

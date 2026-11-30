-- Prove2me | Theorems.hex_60.hex_4e.Thm_GroundTheory_Automorphic_AutomorphicForm_mem_automorphicForms
-- name    : GroundTheory.Automorphic.AutomorphicForm.mem_automorphicForms
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:34:29.934399+00:00
-- url     : https://prove2.me/theorems/604e3c36-0c2f-4be5-b810-e9e44808f8dd
-- title:
--   Automorphic Form: mem automorphic Forms
-- statement:
--   The Automorphic Form construction uses the mem automorphic Forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/HasModerateGrowthZero.lean#L202-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/HasModerateGrowthZero.lean#L202-L204

import Mathlib
import Definitions.hex_a0.hex_43.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ArchSliceUAction
import Definitions.hex_aa.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_HasModerateGrowthZero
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
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
set_option linter.unusedSectionVars false

theorem GroundTheory.Automorphic.AutomorphicForm.mem_automorphicForms {φ : AdelicGLn.AdelicGL K n → ℂ} :
    φ ∈ automorphicForms K n ↔ IsAutomorphicForm φ := by sorry

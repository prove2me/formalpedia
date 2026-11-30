-- Prove2me | Theorems.hex_8b.hex_05.Thm_GroundTheory_Automorphic_AutomorphicForm_mem_cuspForms_iff_constantTermPar
-- name    : GroundTheory.Automorphic.AutomorphicForm.mem_cuspForms_iff_constantTermPar
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:30:35.430131+00:00
-- url     : https://prove2.me/theorems/8b053341-d8c4-4b8b-ba3b-0a99e0c9d0c5
-- title:
--   Automorphic Form: mem cusp Forms iff constant Term Par
-- statement:
--   The Automorphic Form construction uses the mem cusp Forms iff constant Term Par property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableParabolic.lean#L319-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableParabolic.lean#L319-L324

import Mathlib
import Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
import Definitions.hex_2f.hex_14.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableParabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {S : Finset ℕ}

theorem GroundTheory.Automorphic.AutomorphicForm.mem_cuspForms_iff_constantTermPar {φ : AdelicGLn.AdelicGL K n → ℂ} :
    φ ∈ cuspForms K n ↔ IsAutomorphicForm φ ∧
      ∀ S : Finset ℕ, (∃ s ∈ S, 0 < s ∧ s < n) → ∀ g, constantTermPar S φ g = 0 := by sorry

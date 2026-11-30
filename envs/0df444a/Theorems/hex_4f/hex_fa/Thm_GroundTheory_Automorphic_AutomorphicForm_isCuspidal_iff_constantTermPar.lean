-- Prove2me | Theorems.hex_4f.hex_fa.Thm_GroundTheory_Automorphic_AutomorphicForm_isCuspidal_iff_constantTermPar
-- name    : GroundTheory.Automorphic.AutomorphicForm.isCuspidal_iff_constantTermPar
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:26:03.023104+00:00
-- url     : https://prove2.me/theorems/4ffab4fe-2fc0-50f0-b9cf-106ef07b9bd5
-- title:
--   Automorphic Form: is Cuspidal iff constant Term Par
-- statement:
--   The Automorphic Form construction uses the is Cuspidal iff constant Term Par property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableParabolic.lean#L312-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableParabolic.lean#L312-L317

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

theorem GroundTheory.Automorphic.AutomorphicForm.isCuspidal_iff_constantTermPar {φ : AdelicGLn.AdelicGL K n → ℂ} (hφ : Continuous φ) :
    IsCuspidal φ ↔
      ∀ S : Finset ℕ, (∃ s ∈ S, 0 < s ∧ s < n) → ∀ g, constantTermPar S φ g = 0 := by sorry

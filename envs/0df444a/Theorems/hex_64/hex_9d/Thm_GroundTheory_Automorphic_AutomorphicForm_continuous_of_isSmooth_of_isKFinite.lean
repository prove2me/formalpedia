-- Prove2me | Theorems.hex_64.hex_9d.Thm_GroundTheory_Automorphic_AutomorphicForm_continuous_of_isSmooth_of_isKFinite
-- name    : GroundTheory.Automorphic.AutomorphicForm.continuous_of_isSmooth_of_isKFinite
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:19:35.80039+00:00
-- url     : https://prove2.me/theorems/649df983-7182-5ed3-9853-ef5b0db8ec8c
-- title:
--   Automorphic Form: continuous of is Smooth of is KFinite
-- statement:
--   The Automorphic Form construction uses the continuous of is Smooth of is KFinite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Uniform.lean#L190-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Uniform.lean#L190-L218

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
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction

theorem GroundTheory.Automorphic.AutomorphicForm.continuous_of_isSmooth_of_isKFinite {φ : AdelicGLn.AdelicGL K n → ℂ} (hs : IsSmooth φ)
    (hk : IsKFinite φ) : Continuous φ := by sorry

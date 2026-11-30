-- Prove2me | Theorems.hex_7f.hex_f3.Thm_GroundTheory_Automorphic_AutomorphicForm_exists_openSubgroup_rightInvariant
-- name    : GroundTheory.Automorphic.AutomorphicForm.exists_openSubgroup_rightInvariant
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:17:10.851762+00:00
-- url     : https://prove2.me/theorems/7ff3e770-2f75-5390-a9db-56c260b204a1
-- title:
--   Automorphic Form: exists open Subgroup right Invariant
-- statement:
--   The Automorphic Form construction uses the exists open Subgroup right Invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Uniform.lean#L104-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Uniform.lean#L104-L188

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

theorem GroundTheory.Automorphic.AutomorphicForm.exists_openSubgroup_rightInvariant {φ : AdelicGLn.AdelicGL K n → ℂ} (hs : IsSmooth φ)
    (hk : IsKFinite φ) :
    ∃ U : OpenSubgroup (AdelicGLn.FiniteAdelicGL K n),
      (U : Set (AdelicGLn.FiniteAdelicGL K n)) ⊆ AdelicGLn.integralFiniteGL K n ∧
        ∀ g, ∀ u ∈ U, φ (g * finEmb K n u) = φ g := by sorry

-- Prove2me | Theorems.hex_9f.hex_ed.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmooth_eventually_mul_finEmb_mul
-- name    : GroundTheory.Automorphic.AutomorphicForm.IsSmooth.eventually_mul_finEmb_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:16:18.86215+00:00
-- url     : https://prove2.me/theorems/9fed3a32-345b-5834-8929-563ef0222d1b
-- title:
--   Is Smooth: eventually mul fin Emb mul
-- statement:
--   The Is Smooth construction uses the eventually mul fin Emb mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Uniform.lean#L91-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Uniform.lean#L91-L102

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

theorem GroundTheory.Automorphic.AutomorphicForm.IsSmooth.eventually_mul_finEmb_mul {φ : AdelicGLn.AdelicGL K n → ℂ} (hφ : IsSmooth φ)
    (g k : AdelicGLn.AdelicGL K n) :
    ∀ᶠ y in 𝓝 (1 : AdelicGLn.FiniteAdelicGL K n), φ (g * finEmb K n y * k) = φ (g * k) := by sorry

-- Prove2me | Theorems.hex_80.hex_ac.Thm_GroundTheory_Automorphic_AutomorphicForm_constantTerm_eq_setIntegral
-- name    : GroundTheory.Automorphic.AutomorphicForm.constantTerm_eq_setIntegral
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:19:04.871132+00:00
-- url     : https://prove2.me/theorems/80ac17a6-25fa-5653-b14f-0718a80cf429
-- title:
--   Automorphic Form: constant Term eq set Integral
-- statement:
--   The Automorphic Form construction uses the constant Term eq set Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/ConstantTerm.lean#L169-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/ConstantTerm.lean#L169-L174

import Mathlib
import Definitions.hex_6f.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Uniform
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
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
variable {K : Type*} [Field K] [NumberField K] {n r : ℕ}
variable (K n r)
variable {K n r}

theorem GroundTheory.Automorphic.AutomorphicForm.constantTerm_eq_setIntegral {φ : AdelicGLn.AdelicGL K n → ℂ} (hφ : IsLeftInvariant φ)
    {D : Set (UPos n r → 𝔸[K])}
    (hD : IsAddFundamentalDomain (unipLattice K n r) D (unipMeasure K n r))
    (g : AdelicGLn.AdelicGL K n) :
    constantTerm r φ g = ∫ X in D, φ (unipGL X * g) ∂unipMeasure K n r := by sorry

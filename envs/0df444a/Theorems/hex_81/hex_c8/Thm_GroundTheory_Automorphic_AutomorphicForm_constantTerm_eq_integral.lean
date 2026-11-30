-- Prove2me | Theorems.hex_81.hex_c8.Thm_GroundTheory_Automorphic_AutomorphicForm_constantTerm_eq_integral
-- name    : GroundTheory.Automorphic.AutomorphicForm.constantTerm_eq_integral
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:26:03.101159+00:00
-- url     : https://prove2.me/theorems/81c82a69-1154-5759-ae8b-1d85a8c4022a
-- title:
--   Automorphic Form: constant Term eq integral
-- statement:
--   The Automorphic Form construction uses the constant Term eq integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableParabolic.lean#L154-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableParabolic.lean#L154-L158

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

theorem GroundTheory.Automorphic.AutomorphicForm.constantTerm_eq_integral (r : ℕ) (φ : AdelicGLn.AdelicGL K n → ℂ)
    (g : AdelicGLn.AdelicGL K n) :
    constantTerm r φ g =
      ∫ X, φ (unipGL X * g) ∂(Measure.pi fun _ : UPos n r => boxMeasure K) := by sorry

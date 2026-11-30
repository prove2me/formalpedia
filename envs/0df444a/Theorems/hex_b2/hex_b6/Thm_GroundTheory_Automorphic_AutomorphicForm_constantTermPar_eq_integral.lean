-- Prove2me | Theorems.hex_b2.hex_b6.Thm_GroundTheory_Automorphic_AutomorphicForm_constantTermPar_eq_integral
-- name    : GroundTheory.Automorphic.AutomorphicForm.constantTermPar_eq_integral
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:27:59.577121+00:00
-- url     : https://prove2.me/theorems/b2b6934c-d2c4-4dc1-a2cc-56473cf50d95
-- title:
--   Automorphic Form: constant Term Par eq integral
-- statement:
--   The Automorphic Form construction uses the constant Term Par eq integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableParabolic.lean#L148-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableParabolic.lean#L148-L152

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

theorem GroundTheory.Automorphic.AutomorphicForm.constantTermPar_eq_integral (φ : AdelicGLn.AdelicGL K n → ℂ)
    (g : AdelicGLn.AdelicGL K n) :
    constantTermPar S φ g =
      ∫ X, φ (parGL X * g) ∂(Measure.pi fun _ : PPos n S => boxMeasure K) := by sorry

-- Prove2me | Theorems.hex_4a.hex_67.Thm_GroundTheory_Automorphic_AutomorphicForm_setIntegral_box_eq
-- name    : GroundTheory.Automorphic.AutomorphicForm.setIntegral_box_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:26:08.851126+00:00
-- url     : https://prove2.me/theorems/4a67ca66-400b-5cbe-af3e-d6ed37231457
-- title:
--   Automorphic Form: set Integral box eq
-- statement:
--   The Automorphic Form construction uses the set Integral box eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableParabolic.lean#L110-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableParabolic.lean#L110-L114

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
variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

theorem GroundTheory.Automorphic.AutomorphicForm.setIntegral_box_eq (F : (ι → 𝔸[K]) → ℂ) :
    ∫ X in Set.univ.pi (fun _ : ι => GroundTheory.Global.fundamentalSet K), F X
        ∂(Measure.pi fun _ => GroundTheory.Global.adeleMeasure K) =
      ∫ X, F X ∂(Measure.pi fun _ : ι => boxMeasure K) := by sorry

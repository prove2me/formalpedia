-- Prove2me | Theorems.hex_60.hex_3c.Thm_GroundTheory_Automorphic_AutomorphicForm_integral_box_reindex
-- name    : GroundTheory.Automorphic.AutomorphicForm.integral_box_reindex
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:30:48.029856+00:00
-- url     : https://prove2.me/theorems/603c729a-baf4-45b6-abf7-e441f099f6a3
-- title:
--   Automorphic Form: integral box reindex
-- statement:
--   The Automorphic Form construction uses the integral box reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableParabolic.lean#L133-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableParabolic.lean#L133-L144

import Mathlib
import Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
import Definitions.hex_2f.hex_14.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableParabolic
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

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

theorem GroundTheory.Automorphic.AutomorphicForm.integral_box_reindex (e : ι ≃ ι') (F : (ι' → 𝔸[K]) → ℂ) :
    ∫ Y, F Y ∂(Measure.pi fun _ : ι' => boxMeasure K) =
      ∫ X, F (fun i' => X (e.symm i')) ∂(Measure.pi fun _ : ι => boxMeasure K) := by sorry

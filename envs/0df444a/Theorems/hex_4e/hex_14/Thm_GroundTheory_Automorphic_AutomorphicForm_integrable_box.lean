-- Prove2me | Theorems.hex_4e.hex_14.Thm_GroundTheory_Automorphic_AutomorphicForm_integrable_box
-- name    : GroundTheory.Automorphic.AutomorphicForm.integrable_box
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:26:04.080134+00:00
-- url     : https://prove2.me/theorems/4e14c606-4636-56fc-98cc-6d6a0e29370c
-- title:
--   Automorphic Form: integrable box
-- statement:
--   The Automorphic Form construction uses the integrable box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableParabolic.lean#L116-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableParabolic.lean#L116-L131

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

theorem GroundTheory.Automorphic.AutomorphicForm.integrable_box {F : (ι → 𝔸[K]) → ℂ} (hF : Continuous F) :
    Integrable F (Measure.pi fun _ : ι => boxMeasure K) := by sorry

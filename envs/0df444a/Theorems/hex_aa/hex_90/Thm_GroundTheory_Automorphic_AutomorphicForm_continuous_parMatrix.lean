-- Prove2me | Theorems.hex_aa.hex_90.Thm_GroundTheory_Automorphic_AutomorphicForm_continuous_parMatrix
-- name    : GroundTheory.Automorphic.AutomorphicForm.continuous_parMatrix
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:26:03.103805+00:00
-- url     : https://prove2.me/theorems/aa900a3b-b88b-5a77-be64-5d1ec13ca19b
-- title:
--   Automorphic Form: continuous par Matrix
-- statement:
--   The Automorphic Form construction uses the continuous par Matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableParabolic.lean#L70-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableParabolic.lean#L70-L76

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

theorem GroundTheory.Automorphic.AutomorphicForm.continuous_parMatrix :
    Continuous (parMatrix : (PPos n S → 𝔸[K]) → Matrix (Fin n) (Fin n) 𝔸[K]) := by sorry

-- Prove2me | Theorems.hex_7a.hex_65.Thm_GroundTheory_Automorphic_AutomorphicForm_coe_parGL_inv
-- name    : GroundTheory.Automorphic.AutomorphicForm.coe_parGL_inv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:26:02.647807+00:00
-- url     : https://prove2.me/theorems/7a65448d-6425-5855-a315-922e122f2ad3
-- title:
--   Automorphic Form: coe par GL inv
-- statement:
--   The Automorphic Form construction uses the coe par GL inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableParabolic.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableParabolic.lean#L54-L57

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
variable {n : ℕ} {S : Finset ℕ} {R : Type*} [CommRing R]

theorem GroundTheory.Automorphic.AutomorphicForm.coe_parGL_inv (X : PPos n S → R) :
    (((parGL X)⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = (parMatrix X).adjugate := by sorry

-- Prove2me | Theorems.hex_7b.hex_cb.Thm_GroundTheory_Automorphic_AutomorphicForm_parGL_eq_unipGL_mul
-- name    : GroundTheory.Automorphic.AutomorphicForm.parGL_eq_unipGL_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:27:54.691456+00:00
-- url     : https://prove2.me/theorems/7bcb3cd9-eba3-4320-add8-d25181a79d9d
-- title:
--   Automorphic Form: par GL eq unip GL mul
-- statement:
--   The Automorphic Form construction uses the par GL eq unip GL mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableParabolic.lean#L226-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableParabolic.lean#L226-L248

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
variable {R : Type*} [CommRing R] {r : ℕ}

theorem GroundTheory.Automorphic.AutomorphicForm.parGL_eq_unipGL_mul (hr : r ∈ S)
    (hmax : ∀ s ∈ S, ∀ i j : Fin n, (i : ℕ) < s → s ≤ (j : ℕ) → s ≤ r)
    (a : {q : PPos n S // IsTop r q} → R) (b : {q : PPos n S // ¬ IsTop r q} → R) :
    parGL (joinPos a b) = unipGL (fun p => a ((topEquiv hr).symm p)) * parGL (joinPos 0 b) := by sorry

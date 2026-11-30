-- Prove2me | Theorems.hex_9b.hex_1c.Thm_GroundTheory_Automorphic_AutomorphicForm_blockEntry_mul_parEntry
-- name    : GroundTheory.Automorphic.AutomorphicForm.blockEntry_mul_parEntry
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:26:00.117358+00:00
-- url     : https://prove2.me/theorems/9b1c517e-7f2e-5d54-b237-69b398d5686f
-- title:
--   Automorphic Form: block Entry mul par Entry
-- statement:
--   The Automorphic Form construction uses the block Entry mul par Entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableParabolic.lean#L212-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableParabolic.lean#L212-L224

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
variable {R : Type*} [CommRing R] {r : ℕ}

theorem GroundTheory.Automorphic.AutomorphicForm.blockEntry_mul_parEntry (hmax : ∀ s ∈ S, ∀ i j : Fin n, (i : ℕ) < s → s ≤ (j : ℕ) → s ≤ r)
    (A : UPos n r → R) (X : PPos n S → R) : blockEntry A * parEntry X = 0 := by sorry

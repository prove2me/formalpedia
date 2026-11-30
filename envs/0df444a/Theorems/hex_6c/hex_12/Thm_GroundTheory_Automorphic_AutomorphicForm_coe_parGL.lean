-- Prove2me | Theorems.hex_6c.hex_12.Thm_GroundTheory_Automorphic_AutomorphicForm_coe_parGL
-- name    : GroundTheory.Automorphic.AutomorphicForm.coe_parGL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:26:02.400698+00:00
-- url     : https://prove2.me/theorems/6c126c57-d364-5d59-9636-1e1c78455a6e
-- title:
--   Automorphic Form: coe par GL
-- statement:
--   The Automorphic Form construction uses the coe par GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableParabolic.lean#L51-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableParabolic.lean#L51-L52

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

theorem GroundTheory.Automorphic.AutomorphicForm.coe_parGL (X : PPos n S → R) :
    ((parGL X : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = parMatrix X := by sorry

attribute [defeq] GroundTheory.Automorphic.AutomorphicForm.coe_parGL

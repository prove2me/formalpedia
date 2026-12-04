-- Prove2me | Theorems.hex_79.hex_ad.Thm_GroundTheory_Automorphic_AutomorphicForm_uActionAF_finRep
-- name    : GroundTheory.Automorphic.AutomorphicForm.uActionAF_finRep
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:43:35.795338+00:00
-- url     : https://prove2.me/theorems/79ad6a7f-b167-56c2-bc88-3c9473a79e1a
-- title:
--   Automorphic Form: u Action AF fin Rep
-- statement:
--   The Automorphic Form construction uses the u Action AF fin Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStable.lean#L356-L361
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStable.lean#L356-L361

import Mathlib
import Definitions.hex_34.hex_fd.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableConv
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Definitions.hex_2f.hex_14.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableParabolic
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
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
attribute [local instance 100] LieRing.ofAssociativeRing
open GroundTheory.Automorphic.AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction

theorem GroundTheory.Automorphic.AutomorphicForm.uActionAF_finRep (u : UEnv K n) (h : AdelicGLn.FiniteAdelicGL K n)
    (φ : automorphicForms K n) :
    uActionAF K n u (finRep K n h φ) = finRep K n h (uActionAF K n u φ) := by sorry

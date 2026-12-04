-- Prove2me | Theorems.hex_d3.hex_11.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleAF___finRep_b9b197213693
-- name    : P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleAF___finRep_b9b197213693
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:52:22.062505+00:00
-- url     : https://prove2.me/theorems/d3118b5d-5e75-51a0-84f8-df0cd7ec54ea
-- title:
--   P2 M Ground Theory Automorphic Automorphic Form gk Module AF   fin Rep b9b197213693: P2 M Ground Theory Automorphic Automorphic Form gk Module AF   fin Rep b9b197213693
-- statement:
--   The P2 M Ground Theory Automorphic Automorphic Form gk Module AF   fin Rep b9b197213693 construction uses the P2 M Ground Theory Automorphic Automorphic Form gk Module AF   fin Rep b9b197213693 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStable.lean#L419-L422
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStable.lean#L419-L422

import Mathlib
import Definitions.hex_34.hex_fd.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableConv
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Definitions.hex_2f.hex_14.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableParabolic
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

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

theorem P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleAF___finRep_b9b197213693 (X : (isExpLieAlgebra K n).lieSubalgebra)
    (h : AdelicGLn.FiniteAdelicGL K n) (φ : automorphicForms K n) :
    (gkModuleAF K n).ρ X (finRep K n h φ) = finRep K n h ((gkModuleAF K n).ρ X φ) := by sorry

alias «GroundTheory».«Automorphic».«AutomorphicForm».«gkModuleAF_ρ_finRep» := P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleAF___finRep_b9b197213693

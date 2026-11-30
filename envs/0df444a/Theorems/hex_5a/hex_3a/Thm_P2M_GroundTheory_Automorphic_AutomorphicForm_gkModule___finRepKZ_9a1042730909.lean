-- Prove2me | Theorems.hex_5a.hex_3a.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___finRepKZ_9a1042730909
-- name    : P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___finRepKZ_9a1042730909
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:44:03.343348+00:00
-- url     : https://prove2.me/theorems/5a3add99-77ca-5a55-a339-e25d6bbd5f8f
-- title:
--   P2 M Ground Theory Automorphic Automorphic Form gk Module   fin Rep KZ 9a1042730909: P2 M Ground Theory Automorphic Automorphic Form gk Module   fin Rep KZ 9a1042730909
-- statement:
--   The P2 M Ground Theory Automorphic Automorphic Form gk Module   fin Rep KZ 9a1042730909 construction uses the P2 M Ground Theory Automorphic Automorphic Form gk Module   fin Rep KZ 9a1042730909 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStructure.lean#L291-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStructure.lean#L291-L294

import Mathlib
import Definitions.hex_70.hex_c3.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_SmoothKZ
import Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction
attribute [local instance 100] LieRing.ofAssociativeRing

theorem P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___finRepKZ_9a1042730909 (k : archCompact K n) (h : AdelicGLn.FiniteAdelicGL K n)
    (v : smoothKZ K n) :
    (gkModule K n).σ k (finRepKZ K n h v) = finRepKZ K n h ((gkModule K n).σ k v) := by sorry

alias «GroundTheory».«Automorphic».«AutomorphicForm».«gkModule_σ_finRepKZ» := P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___finRepKZ_9a1042730909

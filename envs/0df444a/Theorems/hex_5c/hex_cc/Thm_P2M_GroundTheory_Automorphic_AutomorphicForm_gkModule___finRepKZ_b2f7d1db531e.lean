-- Prove2me | Theorems.hex_5c.hex_cc.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___finRepKZ_b2f7d1db531e
-- name    : P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___finRepKZ_b2f7d1db531e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:44:03.300004+00:00
-- url     : https://prove2.me/theorems/5ccced28-1b7c-54cc-9df5-c4b1bab30664
-- title:
--   P2 M Ground Theory Automorphic Automorphic Form gk Module   fin Rep KZ b2f7d1db531e: P2 M Ground Theory Automorphic Automorphic Form gk Module   fin Rep KZ b2f7d1db531e
-- statement:
--   The P2 M Ground Theory Automorphic Automorphic Form gk Module   fin Rep KZ b2f7d1db531e construction uses the P2 M Ground Theory Automorphic Automorphic Form gk Module   fin Rep KZ b2f7d1db531e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStructure.lean#L286-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStructure.lean#L286-L289

import Mathlib
import Definitions.hex_70.hex_c3.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_SmoothKZ
import Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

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

theorem P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___finRepKZ_b2f7d1db531e (X : (isExpLieAlgebra K n).lieSubalgebra)
    (h : AdelicGLn.FiniteAdelicGL K n) (v : smoothKZ K n) :
    (gkModule K n).ρ X (finRepKZ K n h v) = finRepKZ K n h ((gkModule K n).ρ X v) := by sorry

alias «GroundTheory».«Automorphic».«AutomorphicForm».«gkModule_ρ_finRepKZ» := P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___finRepKZ_b2f7d1db531e

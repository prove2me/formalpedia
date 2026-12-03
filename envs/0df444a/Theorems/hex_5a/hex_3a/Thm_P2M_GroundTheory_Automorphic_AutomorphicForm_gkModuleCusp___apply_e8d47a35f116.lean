-- Prove2me | Theorems.hex_5a.hex_3a.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleCusp___apply_e8d47a35f116
-- name    : P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleCusp___apply_e8d47a35f116
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:09:48.23116+00:00
-- url     : https://prove2.me/theorems/5a3a0770-356c-5794-b76a-1277d4d74c94
-- title:
--   P2 M Ground Theory Automorphic Automorphic Form gk Module Cusp   apply e8d47a35f116: P2 M Ground Theory Automorphic Automorphic Form gk Module Cusp   apply e8d47a35f116
-- statement:
--   The P2 M Ground Theory Automorphic Automorphic Form gk Module Cusp   apply e8d47a35f116 construction uses the P2 M Ground Theory Automorphic Automorphic Form gk Module Cusp   apply e8d47a35f116 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStable.lean#L416-L417
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStable.lean#L416-L417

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

theorem P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleCusp___apply_e8d47a35f116 (k : archCompact K n) (φ : cuspForms K n) :
    (gkModuleCusp K n).σ k φ = archCompactRepCusp K n k φ := by sorry

alias «GroundTheory».«Automorphic».«AutomorphicForm».«gkModuleCusp_σ_apply» := P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleCusp___apply_e8d47a35f116

attribute [defeq] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleCusp___apply_e8d47a35f116

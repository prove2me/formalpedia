-- Prove2me | Theorems.hex_68.hex_9a.Thm_GroundTheory_Automorphic_AutomorphicForm_uAction_mem_zkArchSpan
-- name    : GroundTheory.Automorphic.AutomorphicForm.uAction_mem_zkArchSpan
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:37:58.224185+00:00
-- url     : https://prove2.me/theorems/689a4a9f-8c0f-571d-a3d0-9cf4c080b0e0
-- title:
--   Automorphic Form: u Action mem zk Arch Span
-- statement:
--   The Automorphic Form construction uses the u Action mem zk Arch Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableLaplacian.lean#L201-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableLaplacian.lean#L201-L203

import Mathlib
import Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_8e.hex_42.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DcAevalIntertwineAlt
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction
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
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction
variable (φ : archSmooth K n)

theorem GroundTheory.Automorphic.AutomorphicForm.uAction_mem_zkArchSpan {z : UEnv K n} (hz : z ∈ (isExpLieAlgebra K n).centerU)
    {ψ : archSmooth K n} (hψ : ψ ∈ archKSpan φ) : uAction z ψ ∈ zkArchSpan φ := by sorry

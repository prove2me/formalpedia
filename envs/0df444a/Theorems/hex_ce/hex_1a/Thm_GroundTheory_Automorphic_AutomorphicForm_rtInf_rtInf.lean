-- Prove2me | Theorems.hex_ce.hex_1a.Thm_GroundTheory_Automorphic_AutomorphicForm_rtInf_rtInf
-- name    : GroundTheory.Automorphic.AutomorphicForm.rtInf_rtInf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T09:37:34.886404+00:00
-- url     : https://prove2.me/theorems/ce1a87c3-2486-5106-b394-c82d4980d497
-- title:
--   Automorphic Form: rt Inf rt Inf
-- statement:
--   The Automorphic Form construction uses the rt Inf rt Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableLaplacian.lean#L125-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableLaplacian.lean#L125-L128

import Mathlib
import Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_8e.hex_42.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DcAevalIntertwineAlt
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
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

theorem GroundTheory.Automorphic.AutomorphicForm.rtInf_rtInf (a b : archGroup K n) (ψ : archSmooth K n) :
    rtInf a (rtInf b ψ) = rtInf (a * b) ψ := by sorry

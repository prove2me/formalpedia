-- Prove2me | Theorems.hex_52.hex_70.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_listOp_smul
-- name    : GroundTheory.Automorphic.IsExpLieAlgebra.listOp_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:50:56.311701+00:00
-- url     : https://prove2.me/theorems/5270c2d2-e061-5ace-921a-c95aa1bfa97b
-- title:
--   Is Exp Lie Algebra: list Op smul
-- statement:
--   The Is Exp Lie Algebra construction uses the list Op smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/CenterCommute.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/CenterCommute.lean#L28-L32

import Mathlib
import Definitions.hex_2b.hex_4b.Def_GroundTheory_AutomorphicForms_MultiplicityOne_GL2BumpFunctions_ParametrixLie
import Definitions.hex_54.hex_3f.Def_GroundTheory_AutomorphicForms_L2LocalComponents_CenterCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ContDiff
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.IsExpLieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (π : BanachRep G E)

theorem GroundTheory.Automorphic.IsExpLieAlgebra.listOp_smul {v : E} (hv : h.IsSmoothVector π v) (c : ℂ) :
    ∀ L : List 𝔤, h.listOp π L (c • v) = c • h.listOp π L v
  := by sorry

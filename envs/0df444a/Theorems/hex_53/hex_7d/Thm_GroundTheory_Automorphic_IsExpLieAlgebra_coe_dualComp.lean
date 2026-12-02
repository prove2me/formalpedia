-- Prove2me | Theorems.hex_53.hex_7d.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_dualComp
-- name    : GroundTheory.Automorphic.IsExpLieAlgebra.coe_dualComp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T09:39:32.810927+00:00
-- url     : https://prove2.me/theorems/537d050d-ab07-546b-b557-09710a127d80
-- title:
--   Is Exp Lie Algebra: coe dual Comp
-- statement:
--   The Is Exp Lie Algebra construction uses the coe dual Comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GKModules/VectorKernel.lean#L85-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GKModules/VectorKernel.lean#L85-L86

import Mathlib
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_0c.hex_10.Def_GroundTheory_AutomorphicForms_GKModules_Garding
import Definitions.hex_34.hex_fd.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableConv
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Definitions.hex_4b.hex_d5.Def_GroundTheory_AutomorphicForms_GKModules_VectorKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}
open GroundTheory.Automorphic.IsExpLieAlgebra
variable (h : IsExpLieAlgebra G 𝔤)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (π : BanachRep G E)

theorem GroundTheory.Automorphic.IsExpLieAlgebra.coe_dualComp (l : StrongDual ℂ E) (f : h.smoothFuns (F := E)) :
    ((h.dualComp l f : h.smoothFuns (F := ℂ)) : G → ℂ) = fun g => l ((f : G → E) g) := by sorry

attribute [defeq] GroundTheory.Automorphic.IsExpLieAlgebra.coe_dualComp

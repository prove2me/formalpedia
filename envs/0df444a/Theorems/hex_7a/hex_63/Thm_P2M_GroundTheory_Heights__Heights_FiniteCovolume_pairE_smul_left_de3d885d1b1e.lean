-- Prove2me | Theorems.hex_7a.hex_63.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_pairE_smul_left_de3d885d1b1e
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_pairE_smul_left_de3d885d1b1e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:21:53.185834+00:00
-- url     : https://prove2.me/theorems/7a63495d-f61c-59f3-bac4-f54f03828658
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume pair E smul left de3d885d1b1e: P2 M Ground Theory Heights  Heights Finite Covolume pair E smul left de3d885d1b1e
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume pair E smul left de3d885d1b1e construction uses the P2 M Ground Theory Heights  Heights Finite Covolume pair E smul left de3d885d1b1e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/IsIntegralVecCoordsOfMemAdelicLatticeOne.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/IsIntegralVecCoordsOfMemAdelicLatticeOne.lean#L45-L48

import Mathlib
import Definitions.hex_80.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_CoreLatticeEqOfMemCoreStabilizer
import Definitions.hex_64.hex_fc.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Finiteness
import Definitions.hex_30.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsIntegralVecCoordsOfMemAdelicLatticeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open Module Matrix TensorProduct Topology NumberField IsDedekindDomain GroundTheory.Automorphic
  GroundTheory.Global
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [Field E] [NumberField E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ K E)
variable (H : Matrix ι ι E)
variable {H}

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_pairE_smul_left_de3d885d1b1e (β : E) (x y : ι → K ⊗[K] E) :
    pairE H (((1 : K) ⊗ₜ[K] β) • x) y = conj K E β * pairE H x y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«pairE_smul_left» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_pairE_smul_left_de3d885d1b1e

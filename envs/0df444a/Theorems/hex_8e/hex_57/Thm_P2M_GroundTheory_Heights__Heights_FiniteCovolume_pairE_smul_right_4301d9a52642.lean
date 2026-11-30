-- Prove2me | Theorems.hex_8e.hex_57.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_pairE_smul_right_4301d9a52642
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_pairE_smul_right_4301d9a52642
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:21:58.70913+00:00
-- url     : https://prove2.me/theorems/8e5749ce-437e-532c-ac76-48d5dda14e78
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume pair E smul right 4301d9a52642: P2 M Ground Theory Heights  Heights Finite Covolume pair E smul right 4301d9a52642
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume pair E smul right 4301d9a52642 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume pair E smul right 4301d9a52642 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/IsIntegralVecCoordsOfMemAdelicLatticeOne.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/IsIntegralVecCoordsOfMemAdelicLatticeOne.lean#L40-L43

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

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_pairE_smul_right_4301d9a52642 (β : E) (x y : ι → K ⊗[K] E) :
    pairE H x (((1 : K) ⊗ₜ[K] β) • y) = β * pairE H x y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«pairE_smul_right» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_pairE_smul_right_4301d9a52642

-- Prove2me | Theorems.hex_85.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_zsmul_smul_vec_24f9eeb8d35d
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_zsmul_smul_vec_24f9eeb8d35d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:10:26.987054+00:00
-- url     : https://prove2.me/theorems/85bc5ffe-d062-5a69-8b69-3677032d7ce0
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume zsmul smul vec 24f9eeb8d35d: P2 M Ground Theory Heights  Heights Finite Covolume zsmul smul vec 24f9eeb8d35d
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume zsmul smul vec 24f9eeb8d35d construction uses the P2 M Ground Theory Heights  Heights Finite Covolume zsmul smul vec 24f9eeb8d35d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/CoreLatticeEqOfMemCoreStabilizer.lean#L67-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/CoreLatticeEqOfMemCoreStabilizer.lean#L67-L70

import Mathlib
import Definitions.hex_bc.hex_da.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_AdelicLattice
import Definitions.hex_80.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_CoreLatticeEqOfMemCoreStabilizer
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
attribute [local instance] tensorTopology finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [Field E] [NumberField E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] (b : Basis κ K E)

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_zsmul_smul_vec_24f9eeb8d35d {R : Type*} [CommRing R] (n : ℤ) (z : R) (u : ι → R) :
    (n • z) • u = n • (z • u) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«zsmul_smul_vec» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_zsmul_smul_vec_24f9eeb8d35d

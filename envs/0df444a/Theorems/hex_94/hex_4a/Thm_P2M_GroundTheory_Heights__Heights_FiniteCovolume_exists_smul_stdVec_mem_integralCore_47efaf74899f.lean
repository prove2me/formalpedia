-- Prove2me | Theorems.hex_94.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_exists_smul_stdVec_mem_integralCore_47efaf74899f
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_exists_smul_stdVec_mem_integralCore_47efaf74899f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:15:52.926174+00:00
-- url     : https://prove2.me/theorems/944a80f8-5c84-5360-ba8f-27aa58a915a7
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume exists smul std Vec mem integral Core 47efaf74899f: P2 M Ground Theory Heights  Heights Finite Covolume exists smul std Vec mem integral Core 47efaf
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume exists smul std Vec mem integral Core 47efaf74899f construction uses the P2 M Ground Theory Heights  Heights Finite Covolume exists smul std Vec mem integral Core 47efaf74899f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/CoreLatticeEqOfMemCoreStabilizer.lean#L118-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/CoreLatticeEqOfMemCoreStabilizer.lean#L118-L131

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

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_exists_smul_stdVec_mem_integralCore_47efaf74899f (a : ι × κ) :
    ∃ d : K, d ≠ 0 ∧ algebraMap K (FinAdele K) d • stdVec (FinAdele K) b a ∈ integralCore ι b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«exists_smul_stdVec_mem_integralCore» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_exists_smul_stdVec_mem_integralCore_47efaf74899f

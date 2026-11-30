-- Prove2me | Theorems.hex_48.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_smul_mem_integralCore_3bf142707e10
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_smul_mem_integralCore_3bf142707e10
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:15:46.337273+00:00
-- url     : https://prove2.me/theorems/48fa853a-b770-523c-af74-9c141528e49c
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume smul mem integral Core 3bf142707e10: P2 M Ground Theory Heights  Heights Finite Covolume smul mem integral Core 3bf142707e10
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume smul mem integral Core 3bf142707e10 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume smul mem integral Core 3bf142707e10 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/CoreLatticeEqOfMemCoreStabilizer.lean#L60-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/CoreLatticeEqOfMemCoreStabilizer.lean#L60-L65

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

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_smul_mem_integralCore_3bf142707e10 {u : ι → FinAdele K ⊗[K] E} (hu : u ∈ integralCore ι b) (β : 𝓞 E) :
    ((1 : FinAdele K) ⊗ₜ[K] (β : E)) • u ∈ integralCore ι b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«smul_mem_integralCore» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_smul_mem_integralCore_3bf142707e10

-- Prove2me | Theorems.hex_c4.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_isOpen_integralCore_072b0d64a350
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_isOpen_integralCore_072b0d64a350
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:33:54.456191+00:00
-- url     : https://prove2.me/theorems/c41be109-d5dc-4b1d-9954-d4e055341fd9
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume is Open integral Core 072b0d64a350: P2 M Ground Theory Heights  Heights Finite Covolume is Open integral Core 072b0d64a350
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume is Open integral Core 072b0d64a350 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume is Open integral Core 072b0d64a350 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/CoreLatticeEqOfMemCoreStabilizer.lean#L87-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/CoreLatticeEqOfMemCoreStabilizer.lean#L87-L97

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

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_isOpen_integralCore_072b0d64a350 :
    IsOpen (integralCore ι b : Set (ι → FinAdele K ⊗[K] E)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«isOpen_integralCore» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_isOpen_integralCore_072b0d64a350

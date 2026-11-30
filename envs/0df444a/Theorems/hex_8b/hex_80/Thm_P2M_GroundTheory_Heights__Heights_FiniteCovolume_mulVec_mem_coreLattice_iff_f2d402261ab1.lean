-- Prove2me | Theorems.hex_8b.hex_80.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_mulVec_mem_coreLattice_iff_f2d402261ab1
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_mulVec_mem_coreLattice_iff_f2d402261ab1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:15:46.660518+00:00
-- url     : https://prove2.me/theorems/8b806dbd-53db-5843-b489-da15cf961881
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume mul Vec mem core Lattice iff f2d402261ab1: P2 M Ground Theory Heights  Heights Finite Covolume mul Vec mem core Lattice iff f2d402261ab1
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume mul Vec mem core Lattice iff f2d402261ab1 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume mul Vec mem core Lattice iff f2d402261ab1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/CoreLatticeEqOfMemCoreStabilizer.lean#L297-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/CoreLatticeEqOfMemCoreStabilizer.lean#L297-L301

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
variable (H : Matrix ι ι E)
variable {H}

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_mulVec_mem_coreLattice_iff_f2d402261ab1 (γ : unitaryPoints K E H K) (g : unitaryPoints K E H (FinAdele K))
    (x : ι → K ⊗[K] E) :
    unitaryMat γ *ᵥ x ∈ coreLattice b H (finDiag H γ * g) ↔ x ∈ coreLattice b H g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«mulVec_mem_coreLattice_iff» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_mulVec_mem_coreLattice_iff_f2d402261ab1

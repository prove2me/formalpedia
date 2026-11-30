-- Prove2me | Theorems.hex_7d.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_smul_mem_coreLattice_a3aca2a7fb8b
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_smul_mem_coreLattice_a3aca2a7fb8b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:10:25.05811+00:00
-- url     : https://prove2.me/theorems/7db79bb0-4980-5b47-aa86-8e4a1b9d0289
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume smul mem core Lattice a3aca2a7fb8b: P2 M Ground Theory Heights  Heights Finite Covolume smul mem core Lattice a3aca2a7fb8b
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume smul mem core Lattice a3aca2a7fb8b construction uses the P2 M Ground Theory Heights  Heights Finite Covolume smul mem core Lattice a3aca2a7fb8b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/CoreLatticeEqOfMemCoreStabilizer.lean#L289-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/CoreLatticeEqOfMemCoreStabilizer.lean#L289-L292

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

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_smul_mem_coreLattice_a3aca2a7fb8b {g : unitaryPoints K E H (FinAdele K)} {x : ι → K ⊗[K] E}
    (hx : x ∈ coreLattice b H g) (β : 𝓞 E) : ((1 : K) ⊗ₜ[K] (β : E)) • x ∈ coreLattice b H g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«smul_mem_coreLattice» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_smul_mem_coreLattice_a3aca2a7fb8b

-- Prove2me | Theorems.hex_c1.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_mem_coreStabilizer_of_coreLattice_eq_dc9303897780
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_mem_coreStabilizer_of_coreLattice_eq_dc9303897780
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:15:53.842134+00:00
-- url     : https://prove2.me/theorems/c1dc8692-4ae2-54d6-a64f-ae9ec6d34722
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume mem core Stabilizer of core Lattice eq dc9303897780: P2 M Ground Theory Heights  Heights Finite Covolume mem core Stabilizer of core Lattice eq dc93
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume mem core Stabilizer of core Lattice eq dc9303897780 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume mem core Stabilizer of core Lattice eq dc9303897780 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/CoreLatticeEqOfMemCoreStabilizer.lean#L329-L352
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/CoreLatticeEqOfMemCoreStabilizer.lean#L329-L352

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

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_mem_coreStabilizer_of_coreLattice_eq_dc9303897780 {g g' : unitaryPoints K E H (FinAdele K)}
    (h : coreLattice b H g = coreLattice b H g') : g⁻¹ * g' ∈ coreStabilizer b H := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«mem_coreStabilizer_of_coreLattice_eq» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_mem_coreStabilizer_of_coreLattice_eq_dc9303897780

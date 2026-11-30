-- Prove2me | Theorems.hex_d5.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_exists_int_smul_mem_coreLattice_of_dual_16918a64ba62
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_exists_int_smul_mem_coreLattice_of_dual_16918a64ba62
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:21:53.882204+00:00
-- url     : https://prove2.me/theorems/d5d00d8e-55be-5245-a8a9-93bcc3e576de
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume exists int smul mem core Lattice of dual 16918a64ba62: P2 M Ground Theory Heights  Heights Finite Covolume exists int smul mem core Lattice of dual
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume exists int smul mem core Lattice of dual 16918a64ba62 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume exists int smul mem core Lattice of dual 16918a64ba62 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/IsIntegralVecCoordsOfMemAdelicLatticeOne.lean#L141-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/IsIntegralVecCoordsOfMemAdelicLatticeOne.lean#L141-L156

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

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_exists_int_smul_mem_coreLattice_of_dual_16918a64ba62 {H : Matrix ι ι E} (hH : IsUnit H.det) :
    ∃ m : ℤ, m ≠ 0 ∧ ∀ (g : unitaryPoints K E H (FinAdele K)) (y : ι → K ⊗[K] E),
      (∀ x ∈ coreLattice b H g, IsIntegral ℤ (pairE H y x)) → (m : K) • y ∈ coreLattice b H g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«exists_int_smul_mem_coreLattice_of_dual» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_exists_int_smul_mem_coreLattice_of_dual_16918a64ba62

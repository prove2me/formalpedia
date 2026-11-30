-- Prove2me | Theorems.hex_d1.hex_70.Thm_GroundTheory_Automorphic_exists_int_smul_includeRight_mem
-- name    : GroundTheory.Automorphic.exists_int_smul_includeRight_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:47:07.018194+00:00
-- url     : https://prove2.me/theorems/d1708c6e-7e10-5a0b-88fe-4f6da071e42b
-- title:
--   Automorphic: exists int smul include Right mem
-- statement:
--   The Automorphic construction uses the exists int smul include Right mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/AdelicLattice.lean#L530-L565
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/AdelicLattice.lean#L530-L565

import Mathlib
import Definitions.hex_2c.hex_11.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Places
import Definitions.hex_c2.hex_5d.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups_LatticeCompact
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_47.hex_e1.Def_GroundTheory_GlobalFields_Adele_Topology
import Definitions.hex_bc.hex_da.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_AdelicLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix TensorProduct Topology NumberField IsDedekindDomain GroundTheory.Global
attribute [local instance] tensorTopology finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] (b : Basis κ K E)
variable {H : Matrix ι ι E} {b}
variable (H b)

theorem GroundTheory.Automorphic.exists_int_smul_includeRight_mem (β : E) : ∃ D : ℤ, D ≠ 0 ∧
    ∀ (g : unitaryPoints K E H (FinAdele K)) (x : ι → K ⊗[K] E), x ∈ adelicLattice b H g →
      (D : K) • ((Algebra.TensorProduct.includeRight (R := K) (A := K) β : K ⊗[K] E) • x) ∈ adelicLattice b H g := by sorry

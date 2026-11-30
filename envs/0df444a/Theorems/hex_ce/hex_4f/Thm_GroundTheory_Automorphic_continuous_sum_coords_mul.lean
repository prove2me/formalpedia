-- Prove2me | Theorems.hex_ce.hex_4f.Thm_GroundTheory_Automorphic_continuous_sum_coords_mul
-- name    : GroundTheory.Automorphic.continuous_sum_coords_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:48:39.96913+00:00
-- url     : https://prove2.me/theorems/ce4f80be-c9f4-4802-aa53-406a9a7809da
-- title:
--   Automorphic: continuous sum coords mul
-- statement:
--   The Automorphic construction uses the continuous sum coords mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/AdelicLattice.lean#L391-L396
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/AdelicLattice.lean#L391-L396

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
omit [DecidableEq ι]

theorem GroundTheory.Automorphic.continuous_sum_coords_mul (p : ι → FinAdele K ⊗[K] E)
    (C : ι × κ → ι × κ → FinAdele K) :
    Continuous fun z : ι → FinAdele K ⊗[K] E =>
      ∑ a, ∑ c, vecCoords (FinAdele K) b p a * vecCoords (FinAdele K) b z c * C a c := by sorry

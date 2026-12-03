-- Prove2me | Theorems.hex_b3.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_SectionsLattice_eq_zero_of_forall_algHom_complex_01a5a1238cf2
-- name    : P2M_GroundTheory_Heights__Heights_SectionsLattice_eq_zero_of_forall_algHom_complex_01a5a1238cf2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T02:32:43.670314+00:00
-- url     : https://prove2.me/theorems/b3b1be8b-6db5-544d-bbb3-d3c214700736
-- title:
--   P2 M Ground Theory Heights  Heights Sections Lattice eq zero of forall alg Hom complex 01a5a1238cf2: P2 M Ground Theory Heights  Heights Sections Lattice eq zero of forall alg Hom complex 01a5a1238cf2
-- statement:
--   The P2 M Ground Theory Heights  Heights Sections Lattice eq zero of forall alg Hom complex 01a5a1238cf2 construction uses the P2 M Ground Theory Heights  Heights Sections Lattice eq zero of forall alg Hom complex 01a5a1238cf2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ReducedTensors/PAffineNull.lean#L14-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ReducedTensors/PAffineNull.lean#L14-L28

import Mathlib
import Definitions.hex_95.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ReducedTensors_StatementsInj
import Definitions.hex_12.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_ReducedTensors_Imports
import Definitions.hex_de.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ReducedTensors_PAffineNull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField TensorProduct ComplexAt
noncomputable section
open GroundTheory.Heights₂.Heights.SectionsLattice

theorem P2M_GroundTheory_Heights__Heights_SectionsLattice_eq_zero_of_forall_algHom_complex_01a5a1238cf2 {C : Type} [CommRing C] [Algebra ℂ C]
    [Algebra.FiniteType ℂ C] [IsReduced C] (g : C) (hg : ∀ ψ : C →ₐ[ℂ] ℂ, ψ g = 0) : g = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionsLattice».«eq_zero_of_forall_algHom_complex» := P2M_GroundTheory_Heights__Heights_SectionsLattice_eq_zero_of_forall_algHom_complex_01a5a1238cf2

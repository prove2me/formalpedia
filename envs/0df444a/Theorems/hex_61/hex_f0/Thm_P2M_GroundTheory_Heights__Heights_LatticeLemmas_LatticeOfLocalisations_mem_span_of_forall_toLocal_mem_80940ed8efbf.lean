-- Prove2me | Theorems.hex_61.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_mem_span_of_forall_toLocal_mem_80940ed8efbf
-- name    : P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_mem_span_of_forall_toLocal_mem_80940ed8efbf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T15:27:10.670661+00:00
-- url     : https://prove2.me/theorems/61f0ae8a-c0fe-544f-85f7-8e13c4ea337d
-- title:
--   P2 M Ground Theory Heights  Heights Lattice Lemmas Lattice Of Localisations mem span of forall to Local mem 80940ed8efbf: P2 M Ground Theory Heights  Heights Lattice Lemmas Lattice Of Localisations me
-- statement:
--   The P2 M Ground Theory Heights  Heights Lattice Lemmas Lattice Of Localisations mem span of forall to Local mem 80940ed8efbf construction uses the P2 M Ground Theory Heights  Heights Lattice Lemmas Lattice Of Localisations mem span of forall to Local mem 80940ed8efbf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LatticeLemmas/PLatticeOfLocalisations.lean#L166-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LatticeLemmas/PLatticeOfLocalisations.lean#L166-L176

import Mathlib
import Definitions.hex_8c.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_Statements
import Definitions.hex_a0.hex_c8.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_AlgebraMapFMemLocIntegers
import Definitions.hex_8e.hex_4d.Def_GroundTheory_GlobalFields_Adele_Discrete
import Definitions.hex_ad.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLatticeOfLocalisations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LatticeLemmas
open NumberField TensorProduct IsDedekindDomain Submodule
open GroundTheory.Heights₂.Heights
noncomputable section
open GroundTheory.Heights₂.Heights.LatticeLemmas.LatticeOfLocalisations
variable {K : Type*} [Field K] [NumberField K]
variable {V : Type*} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
set_option linter.unusedSectionVars false

theorem P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_mem_span_of_forall_toLocal_mem_80940ed8efbf {ι : Type*} (e : Module.Basis ι K V) {x : V}
    (hx : ∀ v, toLocal v x ∈ localLattice v (span (𝓞 K) (Set.range e))) :
    x ∈ span (𝓞 K) (Set.range e) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LatticeLemmas».«LatticeOfLocalisations».«mem_span_of_forall_toLocal_mem» := P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_mem_span_of_forall_toLocal_mem_80940ed8efbf

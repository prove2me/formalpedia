-- Prove2me | Theorems.hex_50.hex_28.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_LocalGlobalIndex_mem_of_forall_toLocal_mem_f8480636c6e9
-- name    : P2M_GroundTheory_Heights__Heights_LatticeLemmas_LocalGlobalIndex_mem_of_forall_toLocal_mem_f8480636c6e9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T15:27:42.728153+00:00
-- url     : https://prove2.me/theorems/5028d54c-6367-543e-b12f-6f9740c8a4bd
-- title:
--   P2 M Ground Theory Heights  Heights Lattice Lemmas Local Global Index mem of forall to Local mem f8480636c6e9: P2 M Ground Theory Heights  Heights Lattice Lemmas Local Global Index mem of forall to Lo
-- statement:
--   The P2 M Ground Theory Heights  Heights Lattice Lemmas Local Global Index mem of forall to Local mem f8480636c6e9 construction uses the P2 M Ground Theory Heights  Heights Lattice Lemmas Local Global Index mem of forall to Local mem f8480636c6e9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LatticeLemmas/PLocalGlobalIndex.lean#L87-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LatticeLemmas/PLocalGlobalIndex.lean#L87-L134

import Mathlib
import Definitions.hex_1b.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsLocalGlobalIndex
import Definitions.hex_ad.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLatticeOfLocalisations
import Definitions.hex_d9.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLocalChange
import Definitions.hex_c0.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLocalGlobalIndex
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
open GroundTheory.Heights₂.Heights.LatticeLemmas.LocalGlobalIndex
variable {K : Type*} [Field K] [NumberField K]
variable {V : Type*} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

theorem P2M_GroundTheory_Heights__Heights_LatticeLemmas_LocalGlobalIndex_mem_of_forall_toLocal_mem_f8480636c6e9 (M : FullLattice K V) {x : V}
    (hx : ∀ v, toLocal v x ∈ localLattice v M.carrier) : x ∈ M.carrier := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LatticeLemmas».«LocalGlobalIndex».«mem_of_forall_toLocal_mem» := P2M_GroundTheory_Heights__Heights_LatticeLemmas_LocalGlobalIndex_mem_of_forall_toLocal_mem_f8480636c6e9

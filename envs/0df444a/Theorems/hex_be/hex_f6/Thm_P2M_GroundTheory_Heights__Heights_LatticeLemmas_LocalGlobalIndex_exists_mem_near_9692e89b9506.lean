-- Prove2me | Theorems.hex_be.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_LocalGlobalIndex_exists_mem_near_9692e89b9506
-- name    : P2M_GroundTheory_Heights__Heights_LatticeLemmas_LocalGlobalIndex_exists_mem_near_9692e89b9506
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T15:27:40.95328+00:00
-- url     : https://prove2.me/theorems/bef6533f-238d-5592-b34d-bff0791a9cb0
-- title:
--   P2 M Ground Theory Heights  Heights Lattice Lemmas Local Global Index exists mem near 9692e89b9506: P2 M Ground Theory Heights  Heights Lattice Lemmas Local Global Index exists mem near 9692e89b9506
-- statement:
--   The P2 M Ground Theory Heights  Heights Lattice Lemmas Local Global Index exists mem near 9692e89b9506 construction uses the P2 M Ground Theory Heights  Heights Lattice Lemmas Local Global Index exists mem near 9692e89b9506 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LatticeLemmas/PLocalGlobalIndex.lean#L47-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LatticeLemmas/PLocalGlobalIndex.lean#L47-L85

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

theorem P2M_GroundTheory_Heights__Heights_LatticeLemmas_LocalGlobalIndex_exists_mem_near_9692e89b9506 (L : Submodule (𝓞 K) V) (hL : L.FG) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (N : 𝓞 K) (hN : N ≠ 0) (y : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K ⊗[K] V)
    (hy : ∀ v ∈ T, y v ∈ localLattice v L) :
    ∃ x ∈ L, ∀ v ∈ T, ∃ w ∈ localLattice v L,
      toLocal v x - y v = algebraMap K (v.adicCompletion K) (N : K) • w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LatticeLemmas».«LocalGlobalIndex».«exists_mem_near» := P2M_GroundTheory_Heights__Heights_LatticeLemmas_LocalGlobalIndex_exists_mem_near_9692e89b9506

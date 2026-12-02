-- Prove2me | Theorems.hex_d9.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_smul_localLattice_mem_5c885e639ba5
-- name    : P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_smul_localLattice_mem_5c885e639ba5
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T15:27:12.202333+00:00
-- url     : https://prove2.me/theorems/d95b2855-babc-5fd4-ba59-67183fa843a1
-- title:
--   P2 M Ground Theory Heights  Heights Lattice Lemmas Lattice Of Localisations smul local Lattice mem 5c885e639ba5: P2 M Ground Theory Heights  Heights Lattice Lemmas Lattice Of Localisations smul local
-- statement:
--   The P2 M Ground Theory Heights  Heights Lattice Lemmas Lattice Of Localisations smul local Lattice mem 5c885e639ba5 construction uses the P2 M Ground Theory Heights  Heights Lattice Lemmas Lattice Of Localisations smul local Lattice mem 5c885e639ba5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LatticeLemmas/PLatticeOfLocalisations.lean#L230-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LatticeLemmas/PLatticeOfLocalisations.lean#L230-L236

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

theorem P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_smul_localLattice_mem_5c885e639ba5 (v : HeightOneSpectrum (𝓞 K)) {L L' : Submodule (𝓞 K) V} (D : 𝓞 K)
    (h : ∀ m ∈ L, D • m ∈ L') {y : v.adicCompletion K ⊗[K] V} (hy : y ∈ localLattice v L) :
    algebraMap K (v.adicCompletion K) (D : K) • y ∈ localLattice v L' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LatticeLemmas».«LatticeOfLocalisations».«smul_localLattice_mem» := P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_smul_localLattice_mem_5c885e639ba5

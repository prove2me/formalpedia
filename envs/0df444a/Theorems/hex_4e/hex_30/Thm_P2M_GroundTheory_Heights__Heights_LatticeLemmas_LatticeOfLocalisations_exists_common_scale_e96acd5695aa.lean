-- Prove2me | Theorems.hex_4e.hex_30.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_exists_common_scale_e96acd5695aa
-- name    : P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_exists_common_scale_e96acd5695aa
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T15:27:29.12526+00:00
-- url     : https://prove2.me/theorems/4e307654-66fe-5a17-80de-00bc44fee0cc
-- title:
--   P2 M Ground Theory Heights  Heights Lattice Lemmas Lattice Of Localisations exists common scale e96acd5695aa: P2 M Ground Theory Heights  Heights Lattice Lemmas Lattice Of Localisations exists common
-- statement:
--   The P2 M Ground Theory Heights  Heights Lattice Lemmas Lattice Of Localisations exists common scale e96acd5695aa construction uses the P2 M Ground Theory Heights  Heights Lattice Lemmas Lattice Of Localisations exists common scale e96acd5695aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LatticeLemmas/PLatticeOfLocalisations.lean#L198-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LatticeLemmas/PLatticeOfLocalisations.lean#L198-L228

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

theorem P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_exists_common_scale_e96acd5695aa (M₁ : FullLattice K V)
    (N : ∀ v : HeightOneSpectrum (𝓞 K),
      Submodule (v.adicCompletionIntegers K) (v.adicCompletion K ⊗[K] V))
    (hN : ∀ v, IsLocalLattice v (N v)) (hfin : {v | N v ≠ localLattice v M₁.carrier}.Finite) :
    ∃ D : 𝓞 K, D ≠ 0 ∧ ∀ v : HeightOneSpectrum (𝓞 K),
      (∀ y ∈ N v, algebraMap K (v.adicCompletion K) (D : K) • y ∈ localLattice v M₁.carrier) ∧
      (∀ y ∈ localLattice v M₁.carrier, algebraMap K (v.adicCompletion K) (D : K) • y ∈ N v) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LatticeLemmas».«LatticeOfLocalisations».«exists_common_scale» := P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_exists_common_scale_e96acd5695aa

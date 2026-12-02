-- Prove2me | Theorems.hex_ab.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_smul_mem_of_dvd_9b58422b9448
-- name    : P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_smul_mem_of_dvd_9b58422b9448
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T15:27:23.950896+00:00
-- url     : https://prove2.me/theorems/abf631c7-71d1-508b-9e37-5092926d8ee9
-- title:
--   P2 M Ground Theory Heights  Heights Lattice Lemmas Lattice Of Localisations smul mem of dvd 9b58422b9448: P2 M Ground Theory Heights  Heights Lattice Lemmas Lattice Of Localisations smul mem of dvd 9b
-- statement:
--   The P2 M Ground Theory Heights  Heights Lattice Lemmas Lattice Of Localisations smul mem of dvd 9b58422b9448 construction uses the P2 M Ground Theory Heights  Heights Lattice Lemmas Lattice Of Localisations smul mem of dvd 9b58422b9448 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LatticeLemmas/PLatticeOfLocalisations.lean#L37-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LatticeLemmas/PLatticeOfLocalisations.lean#L37-L44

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
variable (v : HeightOneSpectrum (𝓞 K))

theorem P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_smul_mem_of_dvd_9b58422b9448
    (P : Submodule (v.adicCompletionIntegers K) (v.adicCompletion K ⊗[K] V))
    {d D : 𝓞 K} (h : d ∣ D) {y : v.adicCompletion K ⊗[K] V}
    (hy : algebraMap K (v.adicCompletion K) (d : K) • y ∈ P) :
    algebraMap K (v.adicCompletion K) (D : K) • y ∈ P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LatticeLemmas».«LatticeOfLocalisations».«smul_mem_of_dvd» := P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_smul_mem_of_dvd_9b58422b9448

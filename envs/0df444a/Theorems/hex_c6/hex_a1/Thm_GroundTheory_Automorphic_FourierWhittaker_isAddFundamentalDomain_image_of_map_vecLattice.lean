-- Prove2me | Theorems.hex_c6.hex_a1.Thm_GroundTheory_Automorphic_FourierWhittaker_isAddFundamentalDomain_image_of_map_vecLattice
-- name    : GroundTheory.Automorphic.FourierWhittaker.isAddFundamentalDomain_image_of_map_vecLattice
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T22:00:56.131082+00:00
-- url     : https://prove2.me/theorems/c6a1c1b6-4931-5e95-bbc6-1e9b37919c6a
-- title:
--   Fourier Whittaker: is Add Fundamental Domain image of map vec Lattice
-- statement:
--   The Fourier Whittaker construction uses the is Add Fundamental Domain image of map vec Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/IsAddFundamentalDomainImageOfMapVecLattice.lean#L124-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/IsAddFundamentalDomainImageOfMapVecLattice.lean#L124-L146

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_60.hex_cd.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainImageOfMapVecLattice
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Set Filter IsDedekindDomain
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable (K : Type*) [Field K] [NumberField K] (ι : Type*) [Fintype ι]
variable {K ι}

theorem GroundTheory.Automorphic.FourierWhittaker.isAddFundamentalDomain_image_of_map_vecLattice (T : (ι → 𝔸[K]) ≃+ (ι → 𝔸[K]))
    (hT' : Continuous T.symm) (hL : ∀ x, x ∈ vecLattice K ι ↔ T x ∈ vecLattice K ι) :
    IsAddFundamentalDomain (vecLattice K ι) (T '' vecDomain K ι) (vecMeasure K ι) := by sorry

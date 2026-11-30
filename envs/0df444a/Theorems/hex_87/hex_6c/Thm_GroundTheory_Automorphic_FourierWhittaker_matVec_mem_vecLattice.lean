-- Prove2me | Theorems.hex_87.hex_6c.Thm_GroundTheory_Automorphic_FourierWhittaker_matVec_mem_vecLattice
-- name    : GroundTheory.Automorphic.FourierWhittaker.matVec_mem_vecLattice
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T22:01:10.618875+00:00
-- url     : https://prove2.me/theorems/876cbe3f-e778-5b55-ac2f-98bf263f5dac
-- title:
--   Fourier Whittaker: mat Vec mem vec Lattice
-- statement:
--   The Fourier Whittaker construction uses the mat Vec mem vec Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/IsAddFundamentalDomainImageOfMapVecLattice.lean#L192-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/IsAddFundamentalDomainImageOfMapVecLattice.lean#L192-L196

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_60.hex_cd.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainImageOfMapVecLattice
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
variable [DecidableEq ι]

theorem GroundTheory.Automorphic.FourierWhittaker.matVec_mem_vecLattice (M : Matrix ι ι K) {x : ι → 𝔸[K]} (hx : x ∈ vecLattice K ι) :
    matVec M x ∈ vecLattice K ι := by sorry

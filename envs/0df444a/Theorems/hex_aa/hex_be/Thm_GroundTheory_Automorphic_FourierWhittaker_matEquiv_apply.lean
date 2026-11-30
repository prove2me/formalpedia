-- Prove2me | Theorems.hex_aa.hex_be.Thm_GroundTheory_Automorphic_FourierWhittaker_matEquiv_apply
-- name    : GroundTheory.Automorphic.FourierWhittaker.matEquiv_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:03:53.78144+00:00
-- url     : https://prove2.me/theorems/aabe1d08-44f7-41e2-a541-5bfde3eab98b
-- title:
--   Fourier Whittaker: mat Equiv apply
-- statement:
--   The Fourier Whittaker construction uses the mat Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/IsAddFundamentalDomainImageOfMapVecLattice.lean#L189-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/IsAddFundamentalDomainImageOfMapVecLattice.lean#L189-L190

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

theorem GroundTheory.Automorphic.FourierWhittaker.matEquiv_apply (M : GL ι K) (x : ι → 𝔸[K]) :
    matEquiv M x = matVec (M : Matrix ι ι K) x := by sorry

attribute [defeq] GroundTheory.Automorphic.FourierWhittaker.matEquiv_apply

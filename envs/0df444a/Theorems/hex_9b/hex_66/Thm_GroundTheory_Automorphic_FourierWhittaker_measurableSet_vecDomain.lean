-- Prove2me | Theorems.hex_9b.hex_66.Thm_GroundTheory_Automorphic_FourierWhittaker_measurableSet_vecDomain
-- name    : GroundTheory.Automorphic.FourierWhittaker.measurableSet_vecDomain
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:01:17.371899+00:00
-- url     : https://prove2.me/theorems/9b66a019-f56a-5a83-bf32-f71285d29271
-- title:
--   Fourier Whittaker: measurable Set vec Domain
-- statement:
--   The Fourier Whittaker construction uses the measurable Set vec Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/IsAddFundamentalDomainImageOfMapVecLattice.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/IsAddFundamentalDomainImageOfMapVecLattice.lean#L42-L43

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

theorem GroundTheory.Automorphic.FourierWhittaker.measurableSet_vecDomain : MeasurableSet (vecDomain K ι) := by sorry

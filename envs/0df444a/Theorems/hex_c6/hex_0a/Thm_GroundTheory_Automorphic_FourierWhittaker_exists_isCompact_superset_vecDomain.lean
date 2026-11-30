-- Prove2me | Theorems.hex_c6.hex_0a.Thm_GroundTheory_Automorphic_FourierWhittaker_exists_isCompact_superset_vecDomain
-- name    : GroundTheory.Automorphic.FourierWhittaker.exists_isCompact_superset_vecDomain
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:01:18.442029+00:00
-- url     : https://prove2.me/theorems/c60a66a0-20f5-5ae7-b365-c12ce3e7637f
-- title:
--   Fourier Whittaker: exists is Compact superset vec Domain
-- statement:
--   The Fourier Whittaker construction uses the exists is Compact superset vec Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/IsAddFundamentalDomainImageOfMapVecLattice.lean#L72-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/IsAddFundamentalDomainImageOfMapVecLattice.lean#L72-L79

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

theorem GroundTheory.Automorphic.FourierWhittaker.exists_isCompact_superset_vecDomain :
    ∃ C, IsCompact C ∧ vecDomain K ι ⊆ C := by sorry

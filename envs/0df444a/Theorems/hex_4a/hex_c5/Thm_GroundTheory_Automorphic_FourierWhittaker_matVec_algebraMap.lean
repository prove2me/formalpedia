-- Prove2me | Theorems.hex_4a.hex_c5.Thm_GroundTheory_Automorphic_FourierWhittaker_matVec_algebraMap
-- name    : GroundTheory.Automorphic.FourierWhittaker.matVec_algebraMap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T22:00:55.873867+00:00
-- url     : https://prove2.me/theorems/4ac5572d-4631-5a6e-87f6-ba220e7aae7b
-- title:
--   Fourier Whittaker: mat Vec algebra Map
-- statement:
--   The Fourier Whittaker construction uses the mat Vec algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/IsAddFundamentalDomainImageOfMapVecLattice.lean#L170-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/IsAddFundamentalDomainImageOfMapVecLattice.lean#L170-L173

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

theorem GroundTheory.Automorphic.FourierWhittaker.matVec_algebraMap (M : Matrix ι ι K) (ξ : ι → K) :
    matVec M (fun i => algebraMap K 𝔸[K] (ξ i)) = fun i => algebraMap K 𝔸[K] (M.mulVec ξ i) := by sorry

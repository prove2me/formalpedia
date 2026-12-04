-- Prove2me | Theorems.hex_bd.hex_07.Thm_GroundTheory_Global_HeckeCharacter_hasSum_twistCoeff
-- name    : GroundTheory.Global.HeckeCharacter.hasSum_twistCoeff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:59:50.19559+00:00
-- url     : https://prove2.me/theorems/bd076dc7-bbda-5fb2-9f9c-41887d100956
-- title:
--   Hecke Character: has Sum twist Coeff
-- statement:
--   The Hecke Character construction uses the has Sum twist Coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/NonvanishingLandau.lean#L61-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/NonvanishingLandau.lean#L61-L69

import Mathlib
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_55.hex_a8.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingDivisorSum
import Definitions.hex_1d.hex_20.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingLandau
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Complex Topology
  Filter Ideal
open scoped ComplexOrder
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)

theorem GroundTheory.Global.HeckeCharacter.hasSum_twistCoeff (t : ℝ) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun J ↦ χ.twistCoeff t J * (absNorm J : ℂ) ^ (-s)) (χ.LFunction (s + t * I)) := by sorry

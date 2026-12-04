-- Prove2me | Theorems.hex_af.hex_37.Thm_GroundTheory_Global_HeckeCharacter_gammaFactor_one
-- name    : GroundTheory.Global.HeckeCharacter.gammaFactor_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:16:37.553658+00:00
-- url     : https://prove2.me/theorems/af371600-e6eb-5953-90b8-047d300b95f5
-- title:
--   Hecke Character: gamma Factor one
-- statement:
--   The Hecke Character construction uses the gamma Factor one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/DedekindContinuation.lean#L27-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/DedekindContinuation.lean#L27-L41

import Mathlib
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
import Definitions.hex_a8.hex_26.Def_GroundTheory_GlobalFields_TateThesis_DedekindContinuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex Topology Filter Set
open scoped NumberField.AdeleRing Real
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
open Classical

theorem GroundTheory.Global.HeckeCharacter.gammaFactor_one (s : ℂ) :
    (1 : HeckeCharacter K).gammaFactor s =
      Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K := by sorry

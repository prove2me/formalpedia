-- Prove2me | Theorems.hex_b7.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutProjection_specialIdeal_le_contractPrime_2e18a67963f9
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutProjection_specialIdeal_le_contractPrime_2e18a67963f9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:53:00.92863+00:00
-- url     : https://prove2.me/theorems/b7d4baf5-2285-42db-ac1d-1a6f65a8e05e
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Projection special Ideal le contract Prime 2e18a67963f9: P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Projection specia
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Projection special Ideal le contract Prime 2e18a67963f9 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Projection special Ideal le contract Prime 2e18a67963f9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutProjection.lean#L21-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutProjection.lean#L21-L29

import Mathlib
import Definitions.hex_4e.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCutLiesOver
import Definitions.hex_4e.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutProjection

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutProjection_specialIdeal_le_contractPrime_2e18a67963f9 {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {K K' : Type*} [DecidableEq K] [DecidableEq K'] (j : K ↪ K') {ι' : K' → Type*}
    {I : Ideal (MRing (fun k => ι' (j k)) O)} {W : Ideal (MRing ι' O)}
    (h : I ≤ W.comap (rename (FieldNumbers.blockIncl j ι'))) :
    specialIdeal I ≤ FieldNumbers.contractPrime j (specialIdeal W) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«SegreFlagCutProjection».«specialIdeal_le_contractPrime» := P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutProjection_specialIdeal_le_contractPrime_2e18a67963f9

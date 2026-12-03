-- Prove2me | Theorems.hex_49.hex_03.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutContraction_pullDeg_comp_of_eq_zero_2f67803cb9d5
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutContraction_pullDeg_comp_of_eq_zero_2f67803cb9d5
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T00:05:32.296712+00:00
-- url     : https://prove2.me/theorems/4903f2cc-0ccd-50a8-998f-e569d7457097
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Contraction pull Deg comp of eq zero 2f67803cb9d5: P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Contraction pull Deg co
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Contraction pull Deg comp of eq zero 2f67803cb9d5 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Contraction pull Deg comp of eq zero 2f67803cb9d5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutContraction.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutContraction.lean#L16-L23

import Mathlib
import Definitions.hex_4f.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCutProjection
import Definitions.hex_04.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyCN
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_22.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutContraction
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
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutContraction

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutContraction_pullDeg_comp_of_eq_zero_2f67803cb9d5 {K K' : Type*} (j : K ↪ K') (b : K' → ℤ)
    (hb : ∀ o, o ∉ Set.range j → b o = 0) : FieldNumbers.pullDeg j (b ∘ j) = b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«SegreFlagCutContraction».«pullDeg_comp_of_eq_zero» := P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutContraction_pullDeg_comp_of_eq_zero_2f67803cb9d5

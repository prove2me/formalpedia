-- Prove2me | Theorems.hex_81.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutContraction_ratDiv_support_e4e2e70cb7d3
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutContraction_ratDiv_support_e4e2e70cb7d3
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T00:05:34.033158+00:00
-- url     : https://prove2.me/theorems/81b7602a-6a6d-54f2-b221-840f9458d4b3
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Contraction rat Div support e4e2e70cb7d3: P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Contraction rat Div support e4e2
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Contraction rat Div support e4e2e70cb7d3 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Contraction rat Div support e4e2e70cb7d3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutContraction.lean#L46-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutContraction.lean#L46-L59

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
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {K' : Type} [Fintype K'] [DecidableEq K'] {ι' : K' → Type} [∀ o, Fintype (ι' o)]
omit [IsDomain O] [IsDiscreteValuationRing O] [∀ o, Fintype (ι' o)]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutContraction_ratDiv_support_e4e2e70cb7d3 {P W : Ideal (MRing ι' O)} (hPm : _root_.GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomogIdeal P) {cs ch : K' → ℕ}
    {s h : MRing ι' O} (hs : _root_.GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog s cs) (hh : _root_.GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog h ch) (hW : ratDiv P s h W ≠ 0) :
    W.IsPrime ∧ P ≤ W ∧ _root_.GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomogIdeal W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«SegreFlagCutContraction».«ratDiv_support» := P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutContraction_ratDiv_support_e4e2e70cb7d3

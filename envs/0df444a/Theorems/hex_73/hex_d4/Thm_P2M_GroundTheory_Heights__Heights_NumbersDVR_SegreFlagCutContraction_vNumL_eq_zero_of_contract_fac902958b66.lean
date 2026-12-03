-- Prove2me | Theorems.hex_73.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutContraction_vNumL_eq_zero_of_contract_fac902958b66
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutContraction_vNumL_eq_zero_of_contract_fac902958b66
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T00:05:34.647395+00:00
-- url     : https://prove2.me/theorems/73d4568b-f33c-5cf3-917e-9cdc5587df70
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Contraction v Num L eq zero of contract fac902958b66: P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Contraction v Num L
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Contraction v Num L eq zero of contract fac902958b66 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Contraction v Num L eq zero of contract fac902958b66 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutContraction.lean#L61-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutContraction.lean#L61-L104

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutContraction_vNumL_eq_zero_of_contract_fac902958b66 {ϖ : O} (hϖ : Irreducible ϖ) {P W : Ideal (MRing ι' O)} {n : ℕ}
    (hP : IsModelOver P n) [hWp : W.IsPrime] (hPW : P ≤ W) (hWm : _root_.GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomogIdeal W)
    (hϖW : (C ϖ : MRing ι' O) ∈ W) {K : Type} [Fintype K] [DecidableEq K] (j : K ↪ K')
    (hcon : FieldNumbers.relDim (FieldNumbers.contractPrime j (specialIdeal W)) < ((n : ℕ) : WithBot (WithTop ℤ)))
    (l : List (K' → ℤ)) (hl : l.length = n) (hlj : ∀ b ∈ l, ∀ o, o ∉ Set.range j → b o = 0) :
    vNumL W l = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«SegreFlagCutContraction».«vNumL_eq_zero_of_contract» := P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutContraction_vNumL_eq_zero_of_contract_fac902958b66

-- Prove2me | Theorems.hex_50.hex_f7.Thm_P2M_CompanionTheory_RgExh_Dec_L_WyKR_stepCoef_apply__d5e24ec26c1f
-- name    : P2M_CompanionTheory_RgExh_Dec_L_WyKR_stepCoef_apply__d5e24ec26c1f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:43:39.239056+00:00
-- url     : https://prove2.me/theorems/50f7aec6-6c49-53cb-bae5-f3e029ee0c71
-- title:
--   P2 M Companion Theory Rg Exh Dec L Wy KR step Coef apply  d5e24ec26c1f: P2 M Companion Theory Rg Exh Dec L Wy KR step Coef apply  d5e24ec26c1f
-- statement:
--   The P2 M Companion Theory Rg Exh Dec L Wy KR step Coef apply  d5e24ec26c1f construction uses the P2 M Companion Theory Rg Exh Dec L Wy KR step Coef apply  d5e24ec26c1f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/RightKTypes/StepCoefApply.lean#L69-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/RightKTypes/StepCoefApply.lean#L69-L71

import Definitions.hex_35.hex_27.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_RightKTypes_CommuteOmTensRho
import Definitions.hex_bf.hex_bd.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_RightKTypes_StepCoefApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L CompanionTheory.RgExh.Dec.L.WyKR
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {ε : Fin n → Bool} {X : GMod n}

theorem P2M_CompanionTheory_RgExh_Dec_L_WyKR_stepCoef_apply__d5e24ec26c1f (z : ℂ) (c : X.V →ₗ[ℂ] (Matrix (Fin n) (Fin n) ℂ → ℂ)) (j : Fin n) (u : (step X z).V)
    (g : Matrix (Fin n) (Fin n) ℂ) :
    stepCoef X z c j u g = ∑ i, g j i * c ((sv u) i) g := by sorry

alias «CompanionTheory».«RgExh».«Dec».«L».«WyKR».«stepCoef_apply'» := P2M_CompanionTheory_RgExh_Dec_L_WyKR_stepCoef_apply__d5e24ec26c1f

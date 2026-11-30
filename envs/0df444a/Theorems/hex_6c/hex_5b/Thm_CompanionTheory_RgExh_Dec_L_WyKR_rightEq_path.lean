-- Prove2me | Theorems.hex_6c.hex_5b.Thm_CompanionTheory_RgExh_Dec_L_WyKR_rightEq_path
-- name    : CompanionTheory.RgExh.Dec.L.WyKR.rightEq_path
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:43:21.958296+00:00
-- url     : https://prove2.me/theorems/6c5b86cb-b7e6-5331-b945-9c6ac1955b39
-- title:
--   Wy KR: right Eq path
-- statement:
--   The Wy KR construction uses the right Eq path property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/RightKTypes/StepCoefApply.lean#L89-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/RightKTypes/StepCoefApply.lean#L89-L96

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

theorem CompanionTheory.RgExh.Dec.L.WyKR.rightEq_path : ∀ {X : GMod n} (A : KAct ε X) {I : Type} {c : CoefFam X I}, RightEq A c →
    ∀ (χ : Fin n → ℂ) (ss : List (Fin n)),
      RightEq (pathAct A χ ss) (X := path X χ ss) (fun p : I × List (Fin n) => pathCoef X (c p.1) χ ss p.2)
  := by sorry

-- Prove2me | Theorems.hex_66.hex_f3.Thm_CompanionTheory_RgExh_Dec_L_WyKR_stepEmb_inj
-- name    : CompanionTheory.RgExh.Dec.L.WyKR.stepEmb_inj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:02:00.584082+00:00
-- url     : https://prove2.me/theorems/66f3503f-7957-51ee-86ec-997b64e649f6
-- title:
--   Wy KR: step Emb inj
-- statement:
--   The Wy KR construction uses the step Emb inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/RightKTypes/CommuteOmTensRho.lean#L137-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/RightKTypes/CommuteOmTensRho.lean#L137-L143

import Definitions.hex_ae.hex_39.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_RightKTypes_CoefFam
import Definitions.hex_35.hex_27.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_RightKTypes_CommuteOmTensRho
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

theorem CompanionTheory.RgExh.Dec.L.WyKR.stepEmb_inj (A : KAct ε X) (z : ℂ) : Function.Injective (stepEmb A z) := by sorry

-- Prove2me | Theorems.hex_ba.hex_79.Thm_CompanionTheory_RgDs_Hilb_hilbert_square_integrable_of_signature
-- name    : CompanionTheory.RgDs.Hilb.hilbert_square_integrable_of_signature
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:44:58.704905+00:00
-- url     : https://prove2.me/theorems/ba79b7f1-47f6-5173-8a96-bf7e3db5af8a
-- title:
--   Hilb: hilbert square integrable of signature
-- statement:
--   The Hilb construction uses the hilbert square integrable of signature property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/HilbertSpaceModels/HilbertSquareIntegrableOfSignature.lean#L136-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/HilbertSpaceModels/HilbertSquareIntegrableOfSignature.lean#L136-L139

import Definitions.hex_d6.hex_bc.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_HilbertSpaceModels_StepSqInt
import Definitions.hex_55.hex_a4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigLamMemLpOfNe
import Definitions.hex_0b.hex_cf.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_HilbertSpaceModels_HilbertSquareIntegrableOfSignature
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open CompanionTheory CompanionTheory.RgDs CompanionTheory.RgDs.Hilb
open ReciprocityTheory.ChartRestriction.DS

theorem CompanionTheory.RgDs.Hilb.hilbert_square_integrable_of_signature : StepSig → StepSqInt := by sorry

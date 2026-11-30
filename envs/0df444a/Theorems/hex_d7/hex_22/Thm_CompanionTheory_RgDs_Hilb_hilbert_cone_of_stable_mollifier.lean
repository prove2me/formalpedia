-- Prove2me | Theorems.hex_d7.hex_22.Thm_CompanionTheory_RgDs_Hilb_hilbert_cone_of_stable_mollifier
-- name    : CompanionTheory.RgDs.Hilb.hilbert_cone_of_stable_mollifier
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T16:45:07.392746+00:00
-- url     : https://prove2.me/theorems/d72277fb-678f-5f7c-aa74-9960367028f3
-- title:
--   Hilb: hilbert cone of stable mollifier
-- statement:
--   The Hilb construction uses the hilbert cone of stable mollifier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/HilbertSpaceModels/HilbertConeOfStableMollifier.lean#L11-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/HilbertSpaceModels/HilbertConeOfStableMollifier.lean#L11-L67

import Definitions.hex_d6.hex_bc.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_HilbertSpaceModels_StepSqInt
import Definitions.hex_6e.hex_e9.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_HilbertSpaceModels_HilbertConeOfStableMollifier
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open CompanionTheory CompanionTheory.RgDs CompanionTheory.RgDs.Hilb
open ReciprocityTheory.ChartRestriction.DS

theorem CompanionTheory.RgDs.Hilb.hilbert_cone_of_stable_mollifier : StepStable → StepMoll → StepWtSpan → StepCone := by sorry

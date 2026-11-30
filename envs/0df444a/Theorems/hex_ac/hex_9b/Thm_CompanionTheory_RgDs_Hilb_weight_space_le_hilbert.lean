-- Prove2me | Theorems.hex_ac.hex_9b.Thm_CompanionTheory_RgDs_Hilb_weight_space_le_hilbert
-- name    : CompanionTheory.RgDs.Hilb.weight_space_le_hilbert
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T16:45:14.490493+00:00
-- url     : https://prove2.me/theorems/ac9bf9c0-6d83-5e7c-a2ac-d4f69cba94e5
-- title:
--   Hilb: weight space le hilbert
-- statement:
--   The Hilb construction uses the weight space le hilbert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/HilbertSpaceModels/WeightSpaceLeHilbert.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/HilbertSpaceModels/WeightSpaceLeHilbert.lean#L11-L14

import Definitions.hex_d6.hex_bc.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_HilbertSpaceModels_StepSqInt
import Definitions.hex_51.hex_97.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_HilbertSpaceModels_WeightSpaceLeHilbert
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
open CompanionTheory CompanionTheory.RgDs CompanionTheory.RgDs.Hilb
open ReciprocityTheory.ChartRestriction.DS

theorem CompanionTheory.RgDs.Hilb.weight_space_le_hilbert {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
    (Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)) : V1 ε Ψ ≤ Hlam ε Ψ T.w := by sorry

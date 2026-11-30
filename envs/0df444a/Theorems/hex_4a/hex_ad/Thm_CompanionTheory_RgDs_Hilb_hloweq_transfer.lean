-- Prove2me | Theorems.hex_4a.hex_ad.Thm_CompanionTheory_RgDs_Hilb_hloweq_transfer
-- name    : CompanionTheory.RgDs.Hilb.hloweq_transfer
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:45:42.476577+00:00
-- url     : https://prove2.me/theorems/4aad4962-d414-5e93-8c30-77f69ac8112e
-- title:
--   Hilb: hloweq transfer
-- statement:
--   The Hilb construction uses the hloweq transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/HilbertSpaceModels/HilbertLowestWeightOfInputs.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/HilbertSpaceModels/HilbertLowestWeightOfInputs.lean#L17-L21

import Definitions.hex_d6.hex_bc.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_HilbertSpaceModels_StepSqInt
import Definitions.hex_e3.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_VNormSqLowKSubRootLt
import Definitions.hex_34.hex_08.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_BridgeHW
import Definitions.hex_5f.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_BridgeExpK
import Definitions.hex_ff.hex_4d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfCharDataA
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_2a.hex_21.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ComplexNormedInstanceCompat
import Definitions.hex_80.hex_10.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_HilbertSpaceModels_HilbertLowestWeightOfInputs
import Theorems.hex_41.hex_b9.Thm_UpperTheory_Reformulated_B_Re3_hloweq_transfer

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

theorem CompanionTheory.RgDs.Hilb.hloweq_transfer {n : ℕ} {ε : Fin n → Bool} {Λ : Fin n → ℝ} (A : L2 ε →ₗ[ℂ] L2 ε)
    (hAK : ∀ k ∈ Kset ε, ∀ x, A (rreg ε k x) = rreg ε k (A x)) {S : Submodule ℂ (L2 ε)}
    (hinj : ∀ w ∈ S, A w = 0 → w = 0) (hS : Formalism.MainNotions.S.IsKTypeOf ε (rreg ε) Λ S) :
    Formalism.MainNotions.S.IsKTypeOf ε (rreg ε) Λ (S.map A) := by sorry

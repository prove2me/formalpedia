-- Prove2me | Theorems.hex_c4.hex_16.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_root_cone_functional_natural
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.root_cone_functional_natural
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:49:58.250448+00:00
-- url     : https://prove2.me/theorems/c416fc5c-5455-593f-9636-d5cdd8ac6c41
-- title:
--   Lem K: root cone functional natural
-- statement:
--   The Lem K construction uses the root cone functional natural property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/CoordinateEqPartialSumDifference.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/CoordinateEqPartialSumDifference.lean#L14-L24

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_a2.hex_e1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_KhwWeightEqOfIrr
import Definitions.hex_ae.hex_d1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_CoordinateEqPartialSumDifference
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.root_cone_functional_natural (ℓ : (Fin n → ℝ) →ₗ[ℝ] ℝ) (hℓ : ∀ a b : Fin n, a < b → ∃ N : ℕ, ℓ (root a b) = N)
    {β : Fin n → ℝ} (hβ : InRootCone β) : ∃ N : ℕ, ℓ β = N := by sorry

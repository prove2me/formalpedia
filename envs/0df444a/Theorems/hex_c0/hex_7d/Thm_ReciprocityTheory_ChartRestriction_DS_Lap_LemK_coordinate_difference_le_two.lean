-- Prove2me | Theorems.hex_c0.hex_7d.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_coordinate_difference_le_two
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.coordinate_difference_le_two
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:39:39.358026+00:00
-- url     : https://prove2.me/theorems/c07d288e-ddfd-5cff-a727-9a82ea6920a6
-- title:
--   Lem K: coordinate difference le two
-- statement:
--   The Lem K construction uses the coordinate difference le two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/CoordinateEqPartialSumDifference.lean#L80-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/CoordinateEqPartialSumDifference.lean#L80-L89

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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.coordinate_difference_le_two (γ : Fin n → ℝ) (hγ : ∀ k, -1 ≤ kirrPs k γ ∧ kirrPs k γ ≤ 0) (a b : Fin n) :
    |γ a - γ b| ≤ 2 := by sorry

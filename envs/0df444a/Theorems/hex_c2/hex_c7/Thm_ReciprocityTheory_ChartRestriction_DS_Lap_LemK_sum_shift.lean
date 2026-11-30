-- Prove2me | Theorems.hex_c2.hex_c7.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_sum_shift
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.sum_shift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:49:40.510272+00:00
-- url     : https://prove2.me/theorems/c2c7c3be-db78-5e9a-a266-21b492ee56f6
-- title:
--   Lem K: sum shift
-- statement:
--   The Lem K construction uses the sum shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ProdShiftEeVOfCapelli.lean#L82-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ProdShiftEeVOfCapelli.lean#L82-L93

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_d8.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_Expand
import Definitions.hex_48.hex_0b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ProdShiftEeVOfCapelli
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
variable {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.sum_shift (a b : ℕ → X) (N : ℕ) (x : ℂ) :
    ∑ k ∈ range N, x ^ k • a k + x • ∑ k ∈ range N, x ^ k • b k =
      ∑ k ∈ range (N + 1), x ^ k • ((if k < N then a k else 0) + if k = 0 then 0 else b (k - 1)) := by sorry

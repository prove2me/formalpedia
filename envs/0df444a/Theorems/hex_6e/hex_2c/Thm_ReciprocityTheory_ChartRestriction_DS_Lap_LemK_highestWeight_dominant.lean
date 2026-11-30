-- Prove2me | Theorems.hex_6e.hex_2c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_highestWeight_dominant
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.highestWeight_dominant
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:40:44.096708+00:00
-- url     : https://prove2.me/theorems/6e2c7f05-533f-528b-acb6-59d17b1077c6
-- title:
--   Lem K: highest Weight dominant
-- statement:
--   The Lem K construction uses the highest Weight dominant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/PartialSumRootNonneg.lean#L123-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/PartialSumRootNonneg.lean#L123-L144

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_04.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_SchPhiOneApply
import Mathlib
import Definitions.hex_c9.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_PartialSumRootNonneg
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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.highestWeight_dominant {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℂ N] {ε : Fin n → Bool}
    {A : Fin n → Fin n → Module.End ℂ N} (hA : IsGlRep A) (hU : IsKUnitary ε A) {ν : Fin n → ℝ}
    {y : N} (hy0 : y ≠ 0) (hy : IsKHWVec ε A ν y) {a b : Fin n} (hab : a < b) (hε : ε a = ε b) :
    ν b ≤ ν a := by sorry

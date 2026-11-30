-- Prove2me | Theorems.hex_82.hex_d5.Thm_ReciprocityTheory_ChartRestriction_DS_sum_Ico_sCoef_fin
-- name    : ReciprocityTheory.ChartRestriction.DS.sum_Ico_sCoef_fin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:13:56.691398+00:00
-- url     : https://prove2.me/theorems/82d5dcd8-9fa0-5367-b4ec-d36127af2f94
-- title:
--   DS: sum Ico s Coef fin
-- statement:
--   The DS construction uses the sum Ico s Coef fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/SCoefGeTwoOfHc.lean#L82-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/SCoefGeTwoOfHc.lean#L82-L86

import Definitions.hex_1f.hex_82.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FiPmatEqFiOneSmulPmat
import Definitions.hex_24.hex_af.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_SCoefGeTwoOfHc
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.sum_Ico_sCoef_fin (lam : Fin n → ℝ) (a b : Fin n) (h : b ≤ a) :
    ∑ i ∈ Ico (b : ℕ) a, sCoef lam i = wab lam a b := by sorry

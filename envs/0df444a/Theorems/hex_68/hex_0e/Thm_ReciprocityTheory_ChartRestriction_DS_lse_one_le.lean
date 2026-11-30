-- Prove2me | Theorems.hex_68.hex_0e.Thm_ReciprocityTheory_ChartRestriction_DS_lse_one_le
-- name    : ReciprocityTheory.ChartRestriction.DS.lse_one_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:05:21.94605+00:00
-- url     : https://prove2.me/theorems/680e637d-e84f-5d49-92b8-1a1cce97aae1
-- title:
--   DS: lse one le
-- statement:
--   The DS construction uses the lse one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/LseConvexOn.lean#L67-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/LseConvexOn.lean#L67-L73

import Definitions.hex_bf.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_EigenvectorUnitaryMulStar
import Definitions.hex_65.hex_e5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_LseConvexOn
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
variable {ι : Type*} [Fintype ι]

theorem ReciprocityTheory.ChartRestriction.DS.lse_one_le (w y : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hw2 : ∑ i, w i * y i = 0) : 1 ≤ ∑ i, w i * Real.exp (y i) := by sorry

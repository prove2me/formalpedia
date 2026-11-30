-- Prove2me | Theorems.hex_82.hex_5e.Thm_ReciprocityTheory_ChartRestriction_DS_lse_pos
-- name    : ReciprocityTheory.ChartRestriction.DS.lse_pos
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:05:24.215554+00:00
-- url     : https://prove2.me/theorems/825e07bc-d12f-596a-b000-38a2bf7526d6
-- title:
--   DS: lse pos
-- statement:
--   The DS construction uses the lse pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/LseConvexOn.lean#L16-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/LseConvexOn.lean#L16-L25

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

theorem ReciprocityTheory.ChartRestriction.DS.lse_pos (w y : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (t : ℝ) :
    0 < ∑ i, w i * Real.exp (t * y i) := by sorry

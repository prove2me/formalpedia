-- Prove2me | Theorems.hex_7c.hex_a0.Thm_ReciprocityTheory_ChartRestriction_DS_lse_upper
-- name    : ReciprocityTheory.ChartRestriction.DS.lse_upper
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:59:24.638137+00:00
-- url     : https://prove2.me/theorems/7ca02c55-c8b3-55d4-ac9d-bd0975f2ad8f
-- title:
--   DS: lse upper
-- statement:
--   The DS construction uses the lse upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/LseConvexOn.lean#L75-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/LseConvexOn.lean#L75-L90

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

theorem ReciprocityTheory.ChartRestriction.DS.lse_upper (w y : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hw2 : ∑ i, w i * y i = 0) (hy : ∀ i, |y i| ≤ 1) :
    Real.log (∑ i, w i * Real.exp (y i)) ≤ ∑ i, w i * y i ^ 2 := by sorry

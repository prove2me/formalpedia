-- Prove2me | Theorems.hex_60.hex_bb.Thm_ReciprocityTheory_ChartRestriction_DS_jac_neg
-- name    : ReciprocityTheory.ChartRestriction.DS.jac_neg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:58:24.428157+00:00
-- url     : https://prove2.me/theorems/60bb0baf-c8e4-57eb-86bc-2b1f6e038a59
-- title:
--   DS: jac neg
-- statement:
--   The DS construction uses the jac neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/AdKMeasurePreserving.lean#L174-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/AdKMeasurePreserving.lean#L174-L179

import Definitions.hex_8a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_TraceMulSelfEqSumEigenvaluesSq
import Definitions.hex_31.hex_5c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_AdKMeasurePreserving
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

theorem ReciprocityTheory.ChartRestriction.DS.jac_neg {ε : Fin n → Bool} (z : PCoord ε → ℂ) : Jac (-z) = Jac z := by sorry

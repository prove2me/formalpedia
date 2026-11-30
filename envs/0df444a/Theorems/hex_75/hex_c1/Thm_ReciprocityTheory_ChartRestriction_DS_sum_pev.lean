-- Prove2me | Theorems.hex_75.hex_c1.Thm_ReciprocityTheory_ChartRestriction_DS_sum_pev
-- name    : ReciprocityTheory.ChartRestriction.DS.sum_pev
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:06:13.003046+00:00
-- url     : https://prove2.me/theorems/75c11c6a-fc63-5493-aeae-74b9b3c18513
-- title:
--   DS: sum pev
-- statement:
--   The DS construction uses the sum pev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/TraceMulSelfEqSumEigenvaluesSq.lean#L133-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/TraceMulSelfEqSumEigenvaluesSq.lean#L133-L142

import Definitions.hex_c6.hex_39.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PmatIsHermitian
import Definitions.hex_8a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_TraceMulSelfEqSumEigenvaluesSq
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

theorem ReciprocityTheory.ChartRestriction.DS.sum_pev {ε : Fin n → Bool} (z : PCoord ε → ℂ) : ∑ a, pev z a = 0 := by sorry

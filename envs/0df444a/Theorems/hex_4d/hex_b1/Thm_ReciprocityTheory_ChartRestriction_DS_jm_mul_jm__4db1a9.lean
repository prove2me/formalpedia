-- Prove2me | Theorems.hex_4d.hex_b1.Thm_ReciprocityTheory_ChartRestriction_DS_jm_mul_jm__4db1a9
-- name    : ReciprocityTheory.ChartRestriction.DS.jm_mul_jm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:58:26.880622+00:00
-- url     : https://prove2.me/theorems/4db1a993-54ff-5ec6-b500-24a48a7c6547
-- title:
--   DS: jm mul jm
-- statement:
--   The DS construction uses the jm mul jm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/PSpecB.lean#L61-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/PSpecB.lean#L61-L66

import Definitions.hex_8a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_TraceMulSelfEqSumEigenvaluesSq
import Definitions.hex_d2.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PSpecB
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

theorem ReciprocityTheory.ChartRestriction.DS.jm_mul_jm (ε : Fin n → Bool) : Jm ε * Jm ε = 1 := by sorry

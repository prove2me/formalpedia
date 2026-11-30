-- Prove2me | Theorems.hex_5f.hex_65.Thm_ReciprocityTheory_ChartRestriction_DS_cPQ_pos
-- name    : ReciprocityTheory.ChartRestriction.DS.cPQ_pos
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:43:15.119709+00:00
-- url     : https://prove2.me/theorems/5f65951b-9e91-53c9-a836-17bc6bf8d0dc
-- title:
--   DS: c PQ pos
-- statement:
--   The DS construction uses the c PQ pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarMirror.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarMirror.lean#L14-L16

import Definitions.hex_49.hex_2f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarHaar
import Definitions.hex_ee.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarMirror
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

theorem ReciprocityTheory.ChartRestriction.DS.cPQ_pos (ε : Fin n → Bool) : 0 < cPQ ε := by sorry

-- Prove2me | Theorems.hex_66.hex_9a.Thm_ReciprocityTheory_ChartRestriction_DS_adKAux_pev_adK
-- name    : ReciprocityTheory.ChartRestriction.DS.adKAux_pev_adK
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:57:28.74756+00:00
-- url     : https://prove2.me/theorems/669ab191-c61e-5c3e-850f-4c528829e4da
-- title:
--   DS: ad KAux pev ad K
-- statement:
--   The DS construction uses the ad KAux pev ad K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/AdKMeasurePreserving.lean#L80-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/AdKMeasurePreserving.lean#L80-L84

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

theorem ReciprocityTheory.ChartRestriction.DS.adKAux_pev_adK {ε : Fin n → Bool} (k : KG ε) (z : PCoord ε → ℂ) : pev (adK k z) = pev z := by sorry

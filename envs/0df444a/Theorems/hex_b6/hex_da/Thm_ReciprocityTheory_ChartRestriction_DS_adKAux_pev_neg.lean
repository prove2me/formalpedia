-- Prove2me | Theorems.hex_b6.hex_da.Thm_ReciprocityTheory_ChartRestriction_DS_adKAux_pev_neg
-- name    : ReciprocityTheory.ChartRestriction.DS.adKAux_pev_neg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:16:23.674155+00:00
-- url     : https://prove2.me/theorems/b6dabb7f-b3b5-4430-bfca-4b57f6460d85
-- title:
--   DS: ad KAux pev neg
-- statement:
--   The DS construction uses the ad KAux pev neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/AdKMeasurePreserving.lean#L157-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/AdKMeasurePreserving.lean#L157-L172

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

theorem ReciprocityTheory.ChartRestriction.DS.adKAux_pev_neg {ε : Fin n → Bool} (z : PCoord ε → ℂ) :
    univ.val.map (pev (-z)) = univ.val.map (fun a => -pev z a) := by sorry

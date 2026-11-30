-- Prove2me | Theorems.hex_be.hex_d3.Thm_ReciprocityTheory_ChartRestriction_DS_adKAuxJ_mset
-- name    : ReciprocityTheory.ChartRestriction.DS.adKAuxJ_mset
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:58:19.271789+00:00
-- url     : https://prove2.me/theorems/bed3704b-e33c-5f35-bb80-6f4879f24a07
-- title:
--   DS: ad KAux J mset
-- statement:
--   The DS construction uses the ad KAux J mset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/AdKMeasurePreserving.lean#L147-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/AdKMeasurePreserving.lean#L147-L150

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

theorem ReciprocityTheory.ChartRestriction.DS.adKAuxJ_mset (x y : Fin n → ℝ) (h : univ.val.map x = univ.val.map y) : adjointCompactJacobianFactor x = adjointCompactJacobianFactor y := by sorry

-- Prove2me | Theorems.hex_ba.hex_3e.Thm_ReciprocityTheory_ChartRestriction_DS_hs_adK
-- name    : ReciprocityTheory.ChartRestriction.DS.hs_adK
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:58:32.736318+00:00
-- url     : https://prove2.me/theorems/ba3e6854-163a-5190-9a6a-c8552f354d20
-- title:
--   DS: hs ad K
-- statement:
--   The DS construction uses the hs ad K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/AdKMeasurePreserving.lean#L63-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/AdKMeasurePreserving.lean#L63-L78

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

theorem ReciprocityTheory.ChartRestriction.DS.hs_adK {ε : Fin n → Bool} (k : KG ε) (z : PCoord ε → ℂ) :
    hs (pmat (adK k z)) = hs (pmat z) := by sorry

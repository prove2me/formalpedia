-- Prove2me | Theorems.hex_ac.hex_bf.Thm_ReciprocityTheory_ChartRestriction_DS_adK_measurePreserving
-- name    : ReciprocityTheory.ChartRestriction.DS.adK_measurePreserving
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T05:29:59.231126+00:00
-- url     : https://prove2.me/theorems/acbfd1c9-e592-4fd1-bb01-758ff1aec838
-- title:
--   DS: ad K measure Preserving
-- statement:
--   The DS construction uses the ad K measure Preserving property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/AdKMeasurePreserving.lean#L208-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/AdKMeasurePreserving.lean#L208-L250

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

theorem ReciprocityTheory.ChartRestriction.DS.adK_measurePreserving {ε : Fin n → Bool} (k : KG ε) :
    MeasurePreserving (adK k) (volume : Measure (PCoord ε → ℂ)) volume := by sorry

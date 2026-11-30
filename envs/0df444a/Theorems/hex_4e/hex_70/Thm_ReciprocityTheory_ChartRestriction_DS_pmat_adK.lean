-- Prove2me | Theorems.hex_4e.hex_70.Thm_ReciprocityTheory_ChartRestriction_DS_pmat_adK
-- name    : ReciprocityTheory.ChartRestriction.DS.pmat_adK
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T05:01:18.573054+00:00
-- url     : https://prove2.me/theorems/4e70e2e3-a8cb-4c09-838a-8e44c2b53a35
-- title:
--   DS: pmat ad K
-- statement:
--   The DS construction uses the pmat ad K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/AdKMeasurePreserving.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/AdKMeasurePreserving.lean#L54-L55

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

theorem ReciprocityTheory.ChartRestriction.DS.pmat_adK {ε : Fin n → Bool} (k : KG ε) (z : PCoord ε → ℂ) :
    pmat (adK k z) = toMK k * pmat z * (toMK k)ᴴ := by sorry

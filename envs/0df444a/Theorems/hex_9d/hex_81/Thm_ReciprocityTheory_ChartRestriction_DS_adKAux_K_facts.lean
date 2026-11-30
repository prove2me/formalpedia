-- Prove2me | Theorems.hex_9d.hex_81.Thm_ReciprocityTheory_ChartRestriction_DS_adKAux_K_facts
-- name    : ReciprocityTheory.ChartRestriction.DS.adKAux_K_facts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:29:04.109201+00:00
-- url     : https://prove2.me/theorems/9d814fdb-c272-44c9-bac4-f84d45d38237
-- title:
--   DS: ad KAux K facts
-- statement:
--   The DS construction uses the ad KAux K facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/AdKMeasurePreserving.lean#L17-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/AdKMeasurePreserving.lean#L17-L31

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

theorem ReciprocityTheory.ChartRestriction.DS.adKAux_K_facts {ε : Fin n → Bool} (k : KG ε) :
    (toMK k)ᴴ * toMK k = 1 ∧ toMK k * Jm ε = Jm ε * toMK k ∧ (toMK k)ᴴ * Jm ε = Jm ε * (toMK k)ᴴ := by sorry

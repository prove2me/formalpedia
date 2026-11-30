-- Prove2me | Theorems.hex_b2.hex_af.Thm_ReciprocityTheory_ChartRestriction_DS_lf_rhoN_sub_nat
-- name    : ReciprocityTheory.ChartRestriction.DS.lf_rhoN_sub_nat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:01:18.347208+00:00
-- url     : https://prove2.me/theorems/b2aff185-7d14-576c-b27c-e04780f5ef6b
-- title:
--   DS: lf rho N sub nat
-- statement:
--   The DS construction uses the lf rho N sub nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/LowFockD.lean#L59-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/LowFockD.lean#L59-L67

import Definitions.hex_78.hex_fc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents
import Definitions.hex_ab.hex_9c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_WeylPos
import Definitions.hex_46.hex_66.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CarSumSqZeroOfAnti
import Definitions.hex_2a.hex_37.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.lf_rhoN_sub_nat (ε : Fin n → Bool) {a b : Fin n} (hab : a < b) (he : ε a = ε b) :
    ∃ m : ℕ, rhoN ε a - rhoN ε b = m := by sorry

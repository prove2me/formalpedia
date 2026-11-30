-- Prove2me | Theorems.hex_7e.hex_e4.Thm_ReciprocityTheory_ChartRestriction_DS_lf_rhoHol_eq
-- name    : ReciprocityTheory.ChartRestriction.DS.lf_rhoHol_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:59:54.814278+00:00
-- url     : https://prove2.me/theorems/7ee47168-ce6c-5c65-8ff6-89c57ba44008
-- title:
--   DS: lf rho Hol eq
-- statement:
--   The DS construction uses the lf rho Hol eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/LowFockD.lean#L69-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/LowFockD.lean#L69-L70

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

theorem ReciprocityTheory.ChartRestriction.DS.lf_rhoHol_eq (ε : Fin n → Bool) {a b : Fin n} (he : ε a = ε b) : rhoHol ε a = rhoHol ε b := by sorry

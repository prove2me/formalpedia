-- Prove2me | Theorems.hex_da.hex_0a.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_Cone_kl_adL_apply
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.Cone.kl_adL_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:09:18.726733+00:00
-- url     : https://prove2.me/theorems/da0a5658-2cf2-5a11-ae87-97d6b2e18a38
-- title:
--   Cone: kl ad L apply
-- statement:
--   The Cone construction uses the kl ad L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/InnerCompactWordActionAdjoint.lean#L38-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/InnerCompactWordActionAdjoint.lean#L38-L47

import Definitions.hex_bc.hex_32.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_IsKRelationCompactWordAction
import Definitions.hex_c0.hex_9a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_KUnitB
import Definitions.hex_4f.hex_dc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_InnerCompactWordActionAdjoint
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
open scoped InnerProductSpace ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK ReciprocityTheory.ChartRestriction.DS.Lap.LemK.Cone
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.Cone.kl_adL_apply (a b : Fin n) (p q : Fin n × Fin n) :
    adL a b p q = (if b = p.1 ∧ q = (a, p.2) then 1 else 0) - (if p.2 = a ∧ q = (p.1, b) then 1 else 0) := by sorry

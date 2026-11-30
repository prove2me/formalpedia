-- Prove2me | Theorems.hex_d5.hex_ce.Thm_ReciprocityTheory_ChartRestriction_DS_fm_sgn_star
-- name    : ReciprocityTheory.ChartRestriction.DS.fm_sgn_star
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T17:07:32.02533+00:00
-- url     : https://prove2.me/theorems/d5ce7912-8156-4081-8ed0-e0a5d462e1f0
-- title:
--   DS: fm sgn star
-- statement:
--   The DS construction uses the fm sgn star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/FmFormBAddLeft.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/FmFormBAddLeft.lean#L17-L18

import Definitions.hex_9e.hex_28.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormula
import Definitions.hex_06.hex_85.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_UnitarizeC
import Definitions.hex_11.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_FmFormBAddLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H} {ε : Fin n → Bool}

theorem ReciprocityTheory.ChartRestriction.DS.fm_sgn_star (c : Fin n) : starRingEnd ℂ (if ε c then (1 : ℂ) else -1) = if ε c then 1 else -1 := by sorry

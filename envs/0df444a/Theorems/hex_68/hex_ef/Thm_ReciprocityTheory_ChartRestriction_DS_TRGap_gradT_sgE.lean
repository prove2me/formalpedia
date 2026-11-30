-- Prove2me | Theorems.hex_68.hex_ef.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_gradT_sgE
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.gradT_sgE
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T16:49:41.917526+00:00
-- url     : https://prove2.me/theorems/68ef7a8d-78c0-533e-aaa8-36470175952c
-- title:
--   TRGap: grad T sg E
-- statement:
--   The TRGap construction uses the grad T sg E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/InvoluteExteriorPower.lean#L38-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/InvoluteExteriorPower.lean#L38-L47

import Definitions.hex_7c.hex_9b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TraceIntegralRestrict
import Definitions.hex_23.hex_48.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_InvoluteExteriorPower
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool} {N : Type*} [AddCommGroup N] [Module ℂ N]

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.gradT_sgE (a b : Fin n) :
    gradT (N := N) * sgE ε cpT cmT a b = sgE ε cpT cmT a b * gradT := by sorry

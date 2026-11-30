-- Prove2me | Theorems.hex_93.hex_8b.Thm_ReciprocityTheory_ChartRestriction_L1_trans_taylor_cubic
-- name    : ReciprocityTheory.ChartRestriction.L1.trans_taylor_cubic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:24:00.516415+00:00
-- url     : https://prove2.me/theorems/938be88d-1d68-5813-9d70-27dbb6a36011
-- title:
--   L1: trans taylor cubic
-- statement:
--   The L1 construction uses the trans taylor cubic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/FgAnTrans.lean#L41-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/FgAnTrans.lean#L41-L56

import Mathlib
import Definitions.hex_fa.hex_90.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgAnWp
import Definitions.hex_29.hex_06.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgAnTrans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open PowerSeries Formalism.G Formalism.LT Formalism.L2.Th1.CM
open Formalism.L2.Th1

theorem ReciprocityTheory.ChartRestriction.L1.trans_taylor_cubic (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (a b c : ℂ) :
    F.taylor0 (fun z => a * (f z * (f z * f z)) + (b * f z + c))
      = C a * (F.taylor0 f * (F.taylor0 f * F.taylor0 f)) + (C b * F.taylor0 f + C c) := by sorry

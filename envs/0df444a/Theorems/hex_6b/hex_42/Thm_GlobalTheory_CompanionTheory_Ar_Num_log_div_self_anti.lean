-- Prove2me | Theorems.hex_6b.hex_42.Thm_GlobalTheory_CompanionTheory_Ar_Num_log_div_self_anti
-- name    : GlobalTheory.CompanionTheory.Ar.Num.log_div_self_anti
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:40:44.843375+00:00
-- url     : https://prove2.me/theorems/6b42230c-9a0d-525c-8ac3-b1d7b890b4d9
-- title:
--   Num: log div self anti
-- statement:
--   The Num construction uses the log div self anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/EpsilonScheduleProperties.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/EpsilonScheduleProperties.lean#L11-L13

import Mathlib
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_09.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LoglogQuotNonneg
import Definitions.hex_09.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EpsilonScheduleProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num

theorem GlobalTheory.CompanionTheory.Ar.Num.log_div_self_anti (a b : ℝ) (ha : Real.exp 1 ≤ a) (hab : a ≤ b) :
    Real.log b / b ≤ Real.log a / a := by sorry

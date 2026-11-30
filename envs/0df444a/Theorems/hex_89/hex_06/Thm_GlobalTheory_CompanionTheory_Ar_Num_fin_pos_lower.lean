-- Prove2me | Theorems.hex_89.hex_06.Thm_GlobalTheory_CompanionTheory_Ar_Num_fin_pos_lower
-- name    : GlobalTheory.CompanionTheory.Ar.Num.fin_pos_lower
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:44:36.78113+00:00
-- url     : https://prove2.me/theorems/89062c70-1975-5969-9329-7a48b8881b52
-- title:
--   Num: fin pos lower
-- statement:
--   The Num construction uses the fin pos lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/EpsilonScheduleProperties.lean#L67-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/EpsilonScheduleProperties.lean#L67-L72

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

theorem GlobalTheory.CompanionTheory.Ar.Num.fin_pos_lower (n : ℕ) (a : Fin n → ℝ) (ha : ∀ j, 0 < a j) :
    ∃ b : ℝ, 0 < b ∧ ∀ j, b ≤ a j := by sorry

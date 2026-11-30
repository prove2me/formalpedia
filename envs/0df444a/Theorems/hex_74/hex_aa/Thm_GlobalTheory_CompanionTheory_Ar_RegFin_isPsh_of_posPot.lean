-- Prove2me | Theorems.hex_74.hex_aa.Thm_GlobalTheory_CompanionTheory_Ar_RegFin_isPsh_of_posPot
-- name    : GlobalTheory.CompanionTheory.Ar.RegFin.isPsh_of_posPot
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:41:31.652251+00:00
-- url     : https://prove2.me/theorems/74aacc2a-5953-5ddb-ad98-6f605fabe26d
-- title:
--   Reg Fin: is Psh of pos Pot
-- statement:
--   The Reg Fin construction uses the is Psh of pos Pot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RegularizationGlueBounds.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RegularizationGlueBounds.lean#L11-L16

import Mathlib
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_09.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LoglogQuotNonneg
import Definitions.hex_2a.hex_05.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizationGlueBounds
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RegFin

theorem GlobalTheory.CompanionTheory.Ar.RegFin.isPsh_of_posPot {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
    (Θ : LocPot X) (h : IsPosPot A Θ) : IsPsh A Θ := by sorry

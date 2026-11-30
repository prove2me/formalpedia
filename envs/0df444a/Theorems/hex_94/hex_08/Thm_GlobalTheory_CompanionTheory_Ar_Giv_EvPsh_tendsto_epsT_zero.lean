-- Prove2me | Theorems.hex_94.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_Giv_EvPsh_tendsto_epsT_zero
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.EvPsh.tendsto_epsT_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:58:53.483264+00:00
-- url     : https://prove2.me/theorems/9408a98d-85ec-53c0-8e67-7657196b136e
-- title:
--   Ev Psh: tendsto eps T zero
-- statement:
--   The Ev Psh construction uses the tendsto eps T zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RegularFamilyEventuallySmoothPsh.lean#L15-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RegularFamilyEventuallySmoothPsh.lean#L15-L28

import Mathlib
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_8b.hex_a1.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCutA
import Definitions.hex_86.hex_5c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AnalyticSubsetChartLocal
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_09.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LoglogQuotNonneg
import Definitions.hex_76.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConvergenceStatementHoldsStatement
import Definitions.hex_ef.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalDensityInclusionExclusionStatement
import Definitions.hex_69.hex_67.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedDensityNonnegOffNullSetStatement
import Definitions.hex_b7.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularFamilyEventuallySmoothPsh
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.EvPsh

theorem GlobalTheory.CompanionTheory.Ar.Giv.EvPsh.tendsto_epsT_zero (C : ℝ) :
    Tendsto (fun t => epsT C t) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 0) := by sorry

-- Prove2me | Theorems.hex_9c.hex_3f.Thm_GlobalTheory_CompanionTheory_Ar_Giv_regGlobalStatement_holds
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.regGlobalStatement_holds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:09:59.425891+00:00
-- url     : https://prove2.me/theorems/9c3f502a-805a-5cfb-8c94-5e5baacea094
-- title:
--   Giv: reg Global Statement holds
-- statement:
--   The Giv construction uses the reg Global Statement holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/GlobalRegularizationStatementHolds.lean#L21-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/GlobalRegularizationStatementHolds.lean#L21-L186

import Mathlib
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_09.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LoglogQuotNonneg
import Definitions.hex_32.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalLeviPshRegularizationStatement
import Definitions.hex_84.hex_36.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GluedLocalRegularizationsOnAtlasStatement
import Definitions.hex_49.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizationGlueC2ExplicitStatement
import Definitions.hex_e3.hex_74.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RefineAdaptedAtlasWithGradientStatement
import Definitions.hex_ac.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviNonnegInChartOfPshStatement
import Definitions.hex_f6.hex_83.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SmoothOnOfChartLeviNonnegStatement
import Definitions.hex_ad.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogBoundTransferBetweenRadiiStatement
import Definitions.hex_66.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EpsilonSchedulePropertiesStatement
import Definitions.hex_bf.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizationGlueBoundsStatement
import Definitions.hex_41.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_C2TendstoPullbackThroughChartStatement
import Definitions.hex_7c.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GlobalRegularizationStatementHolds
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv

theorem GlobalTheory.CompanionTheory.Ar.Giv.regGlobalStatement_holds : RegGlobalStatement := by sorry

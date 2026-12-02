-- Prove2me | Theorems.hex_cd.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_PB_LineModel_sysFlag_degNum_zero
-- name    : GlobalTheory.CompanionTheory.Ar.PB.LineModel.sysFlag_degNum_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T18:13:35.340148+00:00
-- url     : https://prove2.me/theorems/cd2c48c1-2392-5290-8734-d2b32af81b95
-- title:
--   Line Model: sys Flag deg Num zero
-- statement:
--   The Line Model construction uses the sys Flag deg Num zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/AffineChartParamCoverProjectiveLine.lean#L176-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/AffineChartParamCoverProjectiveLine.lean#L176-L178

import Mathlib
import Definitions.hex_38.hex_06.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineLogLogRegularized
import Definitions.hex_7d.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLinePartitionContinuousCoe
import Definitions.hex_07.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_IsOpenKappaOpenNeighbourhood
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_68.hex_33.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_AffineChartParamCoverProjectiveLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.LineModel
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P MeasureTheory Matrix
open scoped ComplexOrder

theorem GlobalTheory.CompanionTheory.Ar.PB.LineModel.sysFlag_degNum_zero : sysFlag.degNum (fun _ => ((), 0)) = 1 := by sorry

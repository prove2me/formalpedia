-- Prove2me | Theorems.hex_b4.hex_cd.Thm_GlobalTheory_CompanionTheory_Ar_Giv_unifInt_holds
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.unifInt_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:47:16.17759+00:00
-- url     : https://prove2.me/theorems/b4cd3fb7-0cf2-52a9-8c2d-7fd771be0d61
-- title:
--   Giv: unif Int holds
-- statement:
--   The Giv construction uses the unif Int holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/UniformIntegrabilityStatementHolds.lean#L44-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/UniformIntegrabilityStatementHolds.lean#L44-L126

import Mathlib
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_fc.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_OfListTailLog
import Definitions.hex_78.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassZero
import Definitions.hex_a7.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TailBoundStatementHolds
import Definitions.hex_76.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConvergenceStatementHoldsStatement
import Definitions.hex_04.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedMeasureConvergenceSncStatement
import Definitions.hex_2b.hex_44.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_WeakConvergenceOffZeroSetStatement
import Definitions.hex_0d.hex_77.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformIntegrabilityStatementHolds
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

theorem GlobalTheory.CompanionTheory.Ar.Giv.unifInt_holds : UnifIntStatement := by sorry

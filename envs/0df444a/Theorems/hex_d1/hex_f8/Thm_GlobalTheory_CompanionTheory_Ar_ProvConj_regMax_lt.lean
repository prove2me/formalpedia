-- Prove2me | Theorems.hex_d1.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_ProvConj_regMax_lt
-- name    : GlobalTheory.CompanionTheory.Ar.ProvConj.regMax_lt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:41:31.891042+00:00
-- url     : https://prove2.me/theorems/d1f82349-f328-5ea7-a4fc-0071027ba562
-- title:
--   Prov Conj: reg Max lt
-- statement:
--   The Prov Conj construction uses the reg Max lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/ExistsRingHomComplex.lean#L37-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/ExistsRingHomComplex.lean#L37-L68

import Mathlib
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_e7.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PCutoffs
import Definitions.hex_2a.hex_f9.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_ContinuousTmaxShift
import Definitions.hex_29.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTopNPoly
import Definitions.hex_99.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_JointExample
import Definitions.hex_f3.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PLiftGraphPoints
import Definitions.hex_a7.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TailBoundStatementHolds
import Definitions.hex_e8.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConvergenceStatementHolds
import Definitions.hex_30.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConvergenceRateStatementHolds
import Definitions.hex_8e.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SignedConvergenceStatementHolds
import Definitions.hex_a8.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompChartEventuallyEq
import Definitions.hex_09.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LoglogQuotNonneg
import Definitions.hex_9d.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularFamilyC2PullbackOfSection
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_81.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HsLinksOfMoriwaki
import Definitions.hex_4a.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_OfMoriwaki
import Definitions.hex_a0.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_OfMoriwakiFibreNormPullback
import Definitions.hex_58.hex_af.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ExistsRingHomComplex
import Theorems.hex_fb.hex_32.Thm_P2M_GroundTheory_Heights__Heights_Regular_le_tmax_639e995f5930
import Theorems.hex_b8.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_Regular_tmax_le_5df8adbdca5e
import Theorems.hex_2a.hex_5d.Thm_ReciprocityTheory_AnForm_A_le_tmax
import Theorems.hex_cc.hex_c5.Thm_ReciprocityTheory_AnForm_A_tmax_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ProvConj
open MeasureTheory _root_.Metric Filter Topology
open ReciprocityTheory.AnForm.A ReciprocityTheory.AnForm.M
open GroundTheory.Heights₂.Heights.Regular hiding le_tmax tmax_le
open GroundTheory.Heights₂.Heights.LowerBoundFree ReciprocityTheory.ChartRestriction.G.Geo

theorem GlobalTheory.CompanionTheory.Ar.ProvConj.regMax_lt {ι : Type} [Fintype ι] [Nonempty ι] {ε : ℝ} (hε : 0 < ε) (s t : ι → ℝ) (i : ι)
    (hst : ∀ j, s j ≤ t j) (hi : s i + ε ≤ t i) (hmax : ∀ j, t j ≤ t i) : regMax ε s < regMax ε t := by sorry

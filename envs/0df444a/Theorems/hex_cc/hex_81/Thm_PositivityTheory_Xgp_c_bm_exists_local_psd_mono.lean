-- Prove2me | Theorems.hex_cc.hex_81.Thm_PositivityTheory_Xgp_c_bm_exists_local_psd_mono
-- name    : PositivityTheory.Xgp.c_bm_exists_local.psd_mono
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T11:11:26.742044+00:00
-- url     : https://prove2.me/theorems/cc81f293-13de-52df-a6c5-b59d4707fb37
-- title:
--   c bm exists local: psd mono
-- statement:
--   The c bm exists local construction uses the psd mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XCBmExistsLocal.lean#L91-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XCBmExistsLocal.lean#L91-L99

import Mathlib
import Definitions.hex_ef.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GlobalPairSumGramBoundStatement
import Definitions.hex_8b.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodGramSmoothPuncturedStatement
import Definitions.hex_7a.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodGramComparisonBoundStatement
import Definitions.hex_b6.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramMatrixChangeFrameStatement
import Definitions.hex_7c.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_InteriorPointPolarisedStatement
import Definitions.hex_59.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUniqueStatement
import Definitions.hex_a7.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsIffCentresStatement
import Definitions.hex_9c.hex_20.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCBmExistsSumframe
import Definitions.hex_9b.hex_d8.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_AnalyticRecentre
import Definitions.hex_05.hex_08.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_InBlockChartOfInChart
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_5d.hex_21.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_ExistsFlagModelBaseMetric
import Definitions.hex_e9.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_RootOnFund
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_3e.hex_ac.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCBmExistsLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_local
open GlobalTheory.CompanionTheory.Ar.HodgeMetric Filter Topology

theorem PositivityTheory.Xgp.c_bm_exists_local.psd_mono {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} {r r' : ℝ} (hr : r ≤ r')
    (h : (((r : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - A).PosSemidef) :
    (((r' : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - A).PosSemidef := by sorry

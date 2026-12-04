-- Prove2me | Theorems.hex_8d.hex_0e.Thm_GlobalTheory_CompanionTheory_Ar_Pub_CxChart_segre_ne_zero_of_mem_domCell
-- name    : GlobalTheory.CompanionTheory.Ar.Pub.CxChart.segre_ne_zero_of_mem_domCell
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T13:21:09.521437+00:00
-- url     : https://prove2.me/theorems/8d0eb28d-5c46-517b-8a1f-d5dcde318efa
-- title:
--   Cx Chart: segre ne zero of mem dom Cell
-- statement:
--   The Cx Chart construction uses the segre ne zero of mem dom Cell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LintegralFibreLogNormFinite.lean#L67-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LintegralFibreLogNormFinite.lean#L67-L74

import Mathlib
import Definitions.hex_17.hex_d9.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Metrics__PoincareLelong_e61d89ea90cf58ae
import Definitions.hex_cd.hex_cd.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Metrics__SheetDensityEqSetSheetDensity_cb85824e9bfdd8ba
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_71.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGood
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_d5.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CxPosDens
import Definitions.hex_a5.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CxSimple
import Definitions.hex_6e.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_SegreChartProjObjects
import Definitions.hex_fb.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsSemiPosMassFinite
import Definitions.hex_95.hex_99.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MemChartComponents
import Definitions.hex_ca.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SetFibreFiniteOfGoodProjStatement
import Definitions.hex_2e.hex_30.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AemeasurableCxPosDensityStatement
import Definitions.hex_78.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntegralDensityIndependentProjectionStatement
import Definitions.hex_74.hex_47.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntegrableChartAbsDensityStatement
import Definitions.hex_c9.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ZeroSetChartIdealEqChartSetStatement
import Definitions.hex_ef.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RingKrullDimChartComponentsStatement
import Definitions.hex_ce.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartComponentsFiniteProjectionStatement
import Definitions.hex_67.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartDensityIntegrableStatement
import Definitions.hex_0e.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartSectionNotMemComponentsStatement
import Definitions.hex_72.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsGoodProjFirstCoordinateStatement
import Definitions.hex_27.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MeasurableDomCellLogNormChartStatement
import Definitions.hex_e2.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DomCellLogNormMeasurableInvariantStatement
import Definitions.hex_9b.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsSmoothMetricsNonnegDensityStatement
import Definitions.hex_cb.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LintegralFibreLogNormFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Pub.CxInt GlobalTheory.CompanionTheory.Ar.Pub.CxComp Filter Topology
open ReciprocityTheory.AnForm.R (conePts)
open GlobalTheory.CompanionTheory.Ar.Pub.CxChart (chartSet chartComponents chartSection domCell absLogNorm)
open GroundTheory.Heights₂.Heights (chartProjMatrix chartWeight chartPot chartDens chartAbsDens)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Pub GlobalTheory.CompanionTheory.Ar.Pub.CxChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem GlobalTheory.CompanionTheory.Ar.Pub.CxChart.segre_ne_zero_of_mem_domCell {z : (Σ k, ι k) → ℂ} (hz : ∀ k, ∃ j, z ⟨k, j⟩ ≠ 0)
    {i : (k : K) → ι k} (hi : z ∈ domCell i) : segre z i ≠ 0 := by sorry

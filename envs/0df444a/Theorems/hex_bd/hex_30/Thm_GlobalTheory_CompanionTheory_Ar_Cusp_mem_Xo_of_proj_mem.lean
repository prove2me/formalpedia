-- Prove2me | Theorems.hex_bd.hex_30.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_mem_Xo_of_proj_mem
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.mem_Xo_of_proj_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T17:06:48.744563+00:00
-- url     : https://prove2.me/theorems/bd301cba-c7bb-4c71-b2a7-27fa9b90a0d3
-- title:
--   Cusp: mem Xo of proj mem
-- statement:
--   The Cusp construction uses the mem Xo of proj mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HeightComparisonBetweenModels.lean#L40-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HeightComparisonBetweenModels.lean#L40-L52

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_45.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PositionPot
import Definitions.hex_be.hex_72.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FubiniStudyMetricSmooth
import Definitions.hex_63.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightPshAndBoundsStatement
import Definitions.hex_5f.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightTendstoC2Statement
import Definitions.hex_cf.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralTendstoOffDivisorStatement
import Definitions.hex_4c.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularChartDataPropertiesStatement
import Definitions.hex_a2.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalHolomorphicSectionOfPotentialStatement
import Definitions.hex_d7.hex_12.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntersectionNumberMetricChangeStatement
import Definitions.hex_cd.hex_48.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedHodgeMetricSmoothStatement
import Definitions.hex_c0.hex_91.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_VerticalHodgeMetricLogFormulaStatement
import Definitions.hex_36.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsContinuousMetricRatioStatement
import Definitions.hex_c0.hex_67.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsPositivePotentialDominatingStatement
import Definitions.hex_27.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightTendstoUniformlyStatement
import Definitions.hex_03.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SmoothOnAtlasContinuousStatement
import Definitions.hex_bf.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedHodgeHeightLimitStatement
import Definitions.hex_1e.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HeightComparisonBetweenModels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open MvPolynomial MeasureTheory ReciprocityTheory.AnForm.M
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  {D : ComponentData II Ψ K J Ω W}

theorem GlobalTheory.CompanionTheory.Ar.Cusp.mem_Xo_of_proj_mem {Hd : HodgeData D} {M : XModel D} (S : LogLogRegularisationSetting M D.Xo (muLine Hd))
    {z : (Σ k, J k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal D.y)) (hY : M.proj z ∈ S.R.Yo) : z ∈ D.Xo := by sorry

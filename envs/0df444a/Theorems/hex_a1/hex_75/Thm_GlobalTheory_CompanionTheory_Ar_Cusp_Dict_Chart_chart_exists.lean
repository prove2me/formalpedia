-- Prove2me | Theorems.hex_a1.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_Chart_chart_exists
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Chart.chart_exists
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T17:35:35.112745+00:00
-- url     : https://prove2.me/theorems/a1755f3c-aa1a-5379-b759-8dc2e7088eed
-- title:
--   Chart: chart exists
-- statement:
--   The Chart construction uses the chart exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HolomorphicAdaptedFrameOnBall.lean#L42-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HolomorphicAdaptedFrameOnBall.lean#L42-L161

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
import Definitions.hex_e0.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PPartRealSmul
import Definitions.hex_93.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsAdaptedFrameBisStatement
import Definitions.hex_8e.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PosSemidefOfIntQuadNonneg
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_07.hex_14.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicEigenProjectionOnBallStatement
import Definitions.hex_8f.hex_24.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PeriodExtensionImaginaryFormStatement
import Definitions.hex_4f.hex_10.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenProjectionInEigenspaceStatement
import Definitions.hex_96.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AdaptedFrameHermitianProductStatement
import Definitions.hex_ec.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SignatureUnitaryBlocksInvertibleStatement
import Definitions.hex_17.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AdaptedFrameBallCoordinateStatement
import Definitions.hex_af.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LinearIndependentOfGramDetUnitStatement
import Definitions.hex_09.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicCoefficientsInFrameStatement
import Definitions.hex_2c.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallDomainOpenConvexZeroStatement
import Definitions.hex_00.hex_66.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallPotentialFormulaStatement
import Definitions.hex_18.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogDetChangeStatement
import Definitions.hex_0b.hex_80.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideAlt
import Definitions.hex_b6.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicAdaptedFrameOnBall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Automorphic GlobalTheory.CompanionTheory.Ar.Cusp.Dict
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Dict GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Chart

theorem GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Chart.chart_exists : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (Ψ : Type) [Fintype Ψ] (j j' n g : ℕ) (Λ : Type) [AddCommGroup Λ] [Module (𝓞 E) Λ] (F : UnivFam E Ψ j j' n g Λ) (C : LatEmb F) (A₀ : Ψ → Matrix (Fin (j + j')) (Sg j j') ℂ), C.IsAdapted (F.R 0) A₀ → ∃ (Z : (Fin n → ℂ) → Fin n → ℂ) (G : (Fin n → ℂ) → ℂ), DifferentiableOn ℂ Z (ballDom F.q) ∧ DifferentiableOn ℂ G (ballDom F.q) ∧ (∀ t ∈ ballDom F.q, ∀ A, C.IsAdapted (F.R t) A → Z t = moebBall F.q (fun τ => C.cinv (A₀ τ) τ * A τ) 0) ∧ ∀ t ∈ ballDom F.q, ballPot F.q (Z t) = ballPot F.q t + (G t).re := by sorry

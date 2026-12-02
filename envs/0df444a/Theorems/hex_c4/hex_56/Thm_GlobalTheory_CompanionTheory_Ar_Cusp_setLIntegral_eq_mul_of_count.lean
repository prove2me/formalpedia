-- Prove2me | Theorems.hex_c4.hex_56.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_setLIntegral_eq_mul_of_count
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.setLIntegral_eq_mul_of_count
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:23:19.817666+00:00
-- url     : https://prove2.me/theorems/c456ec36-29d1-5ae0-877d-dd80f9e43cf8
-- title:
--   Cusp: set LIntegral eq mul of count
-- statement:
--   The Cusp construction uses the set LIntegral eq mul of count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FundamentalSetToFundamentalDomain.lean#L99-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FundamentalSetToFundamentalDomain.lean#L99-L122

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_4c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HaarPushforwardEqBallDensityStatement
import Definitions.hex_85.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallAutomorphismInverseExists
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_1e.hex_55.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_NullZero
import Definitions.hex_6a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FundamentalSetToFundamentalDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
variable {G X : Type} [Group G] (p : G → X)

theorem GlobalTheory.CompanionTheory.Ar.Cusp.setLIntegral_eq_mul_of_count [MeasurableSpace G] [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant]
    (Γ₀ : Subgroup G) [Countable Γ₀] (FD : Set G) (hFD : IsFundamentalDomain Γ₀ FD μ) (S : Set G)
    (hS : MeasurableSet S) (f : G → ℝ≥0∞) (hf : Measurable f) (hinv : ∀ γ ∈ Γ₀, ∀ a, f (γ * a) = f a) (N : ℕ∞)
    (hN : ∀ᵐ a ∂μ, {γ : Γ₀ | (γ : G) * a ∈ S}.encard = N) :
    ∫⁻ a in S, f a ∂μ = (N : ℝ≥0∞) * ∫⁻ a in FD, f a ∂μ := by sorry

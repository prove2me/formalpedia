-- Prove2me | Theorems.hex_b5.hex_b1.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_muReg_smooth_log
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.muReg_smooth_log
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:59:53.897482+00:00
-- url     : https://prove2.me/theorems/b5b122ee-4f46-5656-968f-97ee524d517e
-- title:
--   Cusp: mu Reg smooth log
-- statement:
--   The Cusp construction uses the mu Reg smooth log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RegularizedHodgeMetricSmooth.lean#L23-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RegularizedHodgeMetricSmooth.lean#L23-L88

import Mathlib
import Definitions.hex_45.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PositionPot
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_f7.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuRegSmooth
import Definitions.hex_60.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PNbarSmooth
import Definitions.hex_fd.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHermExtend
import Definitions.hex_eb.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PProjSmoothAlong
import Definitions.hex_d1.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHoloInjDerivInj
import Definitions.hex_10.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorPos
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
import Definitions.hex_91.hex_34.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalOrbitChartStatement
import Definitions.hex_a1.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedHodgeMetricSmooth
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
open MuRegSmooth TopNPoly

theorem GlobalTheory.CompanionTheory.Ar.Cusp.muReg_smooth_log : ∀ (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (W : Ψ → Type) [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)] (D : ComponentData II Ψ K J Ω W) (Hd : HodgeData D) (M : XModel D) (S : LogLogRegularisationSetting M D.Xo (muLine Hd)) (B : ℕ), S.IsTied → ∀ᶠ t in 𝓝[>] (0 : ℝ), IsSmoothHerm (muReg Hd S B t) ∧ (muReg Hd S B t).a = muTwDeg Hd B ∧ ∀ z ∈ mcPts (mCoordIdeal D.y), Real.log ((muReg Hd S B t).h z) = Real.log (S.ref.h z) + S.regWeight t (M.proj z) + ∑ p ∈ D.SB B, Real.log (D.vertFactor p z) := by sorry

-- Prove2me | Theorems.hex_c4.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Mix_term_tendsto
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.Mix.term_tendsto
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:50:03.213211+00:00
-- url     : https://prove2.me/theorems/c4e45c0b-efef-58f9-bcaf-6d9395b6b758
-- title:
--   Mix: term tendsto
-- statement:
--   The Mix construction uses the term tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TopMixedLimitOfResolution.lean#L113-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TopMixedLimitOfResolution.lean#L113-L224

import Mathlib
import Definitions.hex_66.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesLimitTTop
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_f7.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuRegSmooth
import Definitions.hex_fd.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHermExtend
import Definitions.hex_d1.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHoloInjDerivInj
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
import Definitions.hex_10.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorPos
import Definitions.hex_eb.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PProjSmoothAlong
import Definitions.hex_5c.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalSectionOfPotentialOnModelStatement
import Definitions.hex_91.hex_34.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalOrbitChartStatement
import Definitions.hex_a2.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalHolomorphicSectionOfPotentialStatement
import Definitions.hex_63.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightPshAndBoundsStatement
import Definitions.hex_5f.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightTendstoC2Statement
import Definitions.hex_4c.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularChartDataPropertiesStatement
import Definitions.hex_99.hex_87.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogRatio
import Definitions.hex_d2.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntersectionNumberTelescopingStatement
import Definitions.hex_50.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightUniformOnCompactStatement
import Definitions.hex_83.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PshDoublePositivePotentialStatement
import Definitions.hex_36.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedHodgeMetricFormulaStatement
import Definitions.hex_5f.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalSectionVerticalFactorStatement
import Definitions.hex_29.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralLimitOnModelStatement
import Definitions.hex_ae.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TopMixedLimitOfResolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar.Giv.Mix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GlobalTheory.CompanionTheory.Ar.Giv.Mix
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {D : ComponentData II Ψ K ι Ω E} {O Lt : Type} [CommRing O] [AddCommGroup Lt] [Module O Lt]

theorem GlobalTheory.CompanionTheory.Ar.Giv.Mix.term_tendsto (X : ComponentSetting D O Lt) (B : ℕ) (Θ : LocPot X.M.Xc) (C₁ t₀ : ℝ) (k i : ℕ)
    (hΘ : IsPotential X.M.atlas Θ) (hΘp : IsPosPot X.M.atlas Θ)
    (hrel : ∀ x, ∀ y₀ ∈ Θ.U x ∩ Set.univ, ∃ U : Set X.M.Xc, IsOpen U ∧ y₀ ∈ U ∧ U ⊆ Θ.U x ∩ Set.univ ∧
      ∃ s : X.M.Xc → (Σ k, ι k) → ℂ, (∀ y' ∈ U, s y' ∈ mcPts (mCoordIdeal D.y) ∧ X.M.proj (s y') = y') ∧
        (∀ p, X.M.atlas.HoloOn U fun y' => s y' p) ∧ ∃ G : X.M.Xc → ℂ, X.M.atlas.HoloOn U G ∧
          ∀ y' ∈ U, Θ.φ x y' - (fun z => Real.log (D.A'.h z)) (s y') = (G y').re)
    (hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), GoodAt X B Θ C₁ t) (h₀ : GoodAt X B Θ C₁ t₀) :
    ∃ l : ℝ, Tendsto (fun t => ptsIntegral (mCoordIdeal D.y)
      (pot (mixWord (n := D.n) (muReg X.H X.S B t) (muReg X.H X.S B t₀) D.A' k i))
      (logRatio (muReg X.H X.S B t) (muReg X.H X.S B t₀))) (𝓝[>] 0) (𝓝 l) := by sorry

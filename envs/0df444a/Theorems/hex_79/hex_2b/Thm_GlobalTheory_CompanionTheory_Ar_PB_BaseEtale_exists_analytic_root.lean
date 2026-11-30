-- Prove2me | Theorems.hex_79.hex_2b.Thm_GlobalTheory_CompanionTheory_Ar_PB_BaseEtale_exists_analytic_root
-- name    : GlobalTheory.CompanionTheory.Ar.PB.BaseEtale.exists_analytic_root
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:22:44.512232+00:00
-- url     : https://prove2.me/theorems/792b815c-5670-5bdf-a99b-263072429241
-- title:
--   Base Etale: exists analytic root
-- statement:
--   The Base Etale construction uses the exists analytic root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagCoverArithmeticSeventh.lean#L83-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagCoverArithmeticSeventh.lean#L83-L107

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_15.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsImg
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_5b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsValueAtOfTorus
import Definitions.hex_a3.hex_df.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AevalNeZeroOfNotMem
import Definitions.hex_ec.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Values
import Definitions.hex_27.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticSeventh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BaseEtale
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]

theorem GlobalTheory.CompanionTheory.Ar.PB.BaseEtale.exists_analytic_root (a : ℕ → W → ℂ) (n : ℕ) (w₀ : W) (θ₀ : ℂ)
    (ha : ∀ e < n, AnalyticAt ℂ (a e) w₀)
    (h0 : (∑ e ∈ Finset.range n, Polynomial.C (a e w₀) * Polynomial.X ^ e).eval θ₀ = 0)
    (h1 : (Polynomial.derivative (∑ e ∈ Finset.range n, Polynomial.C (a e w₀) * Polynomial.X ^ e)).eval θ₀ ≠ 0) :
    ∃ (U : Set W) (ε : ℝ) (r : W → ℂ), IsOpen U ∧ w₀ ∈ U ∧ 0 < ε ∧ AnalyticOnNhd ℂ r U ∧
      ∀ w ∈ U, ∀ θ : ℂ, ‖θ - θ₀‖ < ε →
        (∑ e ∈ Finset.range n, Polynomial.C (a e w) * Polynomial.X ^ e).eval θ = 0 → θ = r w := by sorry

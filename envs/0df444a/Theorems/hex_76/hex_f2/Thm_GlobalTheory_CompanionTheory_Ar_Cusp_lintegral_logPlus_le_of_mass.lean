-- Prove2me | Theorems.hex_76.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_lintegral_logPlus_le_of_mass
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.lintegral_logPlus_le_of_mass
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T18:25:26.076775+00:00
-- url     : https://prove2.me/theorems/76f278e1-1078-5be9-9fa5-23322d486ae9
-- title:
--   Cusp: lintegral log Plus le of mass
-- statement:
--   The Cusp construction uses the lintegral log Plus le of mass property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FirstMinimumIntegralBound.lean#L17-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FirstMinimumIntegralBound.lean#L17-L70

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_26.hex_44.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumAttainedWithBoundsStatement
import Definitions.hex_ae.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumContinuousCuspWeightMeasurableStatement
import Definitions.hex_e3.hex_24.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumIntegralBound
import Theorems.hex_81.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_one
import Theorems.hex_a3.hex_ef.Thm_GlobalTheory_IsBicharacter_one
import Theorems.hex_69.hex_df.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_InjectiveHolomorphicJacobianNeZero_one_73f3fc6a7a25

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
open GroundTheory.Automorphic

theorem GlobalTheory.CompanionTheory.Ar.Cusp.lintegral_logPlus_le_of_mass {X : Type} [MeasurableSpace X] (μ : Measure X) (S : Set X)
    (h0 : μ S ≠ 0) (hT : μ S ≠ ⊤) (lam : X → ℝ) (c : ℝ → X → ℝ≥0∞) (a : ℕ) (ka r : ℝ)
    (lam_meas : Measurable lam) (lam_pos : ∀ z, 0 < lam z) (c_meas : ∀ t, Measurable (c t))
    (ha : 1 ≤ a) (hka : 3 * (a : ℝ) ≤ ka) (hr : 0 < r)
    (fin : ∀ t, 0 < t → ∫⁻ x in S, c t x ∂μ ≠ ⊤)
    (count : ∀ t, 0 < t → t ≤ r → ∀ z, lam z < t → (c t z).toReal ≤ (3 * t / lam z) ^ a)
    (zero : ∀ t, 0 < t → ∀ z, t ≤ lam z → c t z = 0)
    (one : ∀ t, 0 < t → t ≤ r → ∀ z, lam z < t → 1 ≤ (c t z).toReal)
    (scal : ∀ θ t, 0 < θ → 0 < t →
      ∫⁻ x in S, c (θ * t) x ∂μ = ENNReal.ofReal (θ ^ ka) * ∫⁻ x in S, c t x ∂μ) :
    ∫⁻ x in S, ENNReal.ofReal (Real.log (r / lam x)) ∂μ ≤ 3 * μ S := by sorry

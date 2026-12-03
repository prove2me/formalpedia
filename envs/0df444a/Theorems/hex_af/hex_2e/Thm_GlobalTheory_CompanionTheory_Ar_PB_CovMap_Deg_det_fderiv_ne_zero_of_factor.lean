-- Prove2me | Theorems.hex_af.hex_2e.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_Deg_det_fderiv_ne_zero_of_factor
-- name    : GlobalTheory.CompanionTheory.Ar.PB.CovMap.Deg.det_fderiv_ne_zero_of_factor
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:30:40.412271+00:00
-- url     : https://prove2.me/theorems/af2e6207-1921-5053-82d2-92e502e78db4
-- title:
--   Deg: det fderiv ne zero of factor
-- statement:
--   The Deg construction uses the det fderiv ne zero of factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogResolutionCompatiblePullback.lean#L25-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogResolutionCompatiblePullback.lean#L25-L42

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_15.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsImg
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_f1.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicDegreeOneBiholomorphism
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_29.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionCompatiblePullback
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.CovMap GlobalTheory.CompanionTheory.Ar.PB.CovMap.Deg

theorem GlobalTheory.CompanionTheory.Ar.PB.CovMap.Deg.det_fderiv_ne_zero_of_factor {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : (Fin n → ℂ) → Fin n → ℂ} {Q L : (Fin n → ℂ) → E} {t : Fin n → ℂ}
    (hT : DifferentiableAt ℂ T t) (hQ : DifferentiableAt ℂ Q (T t)) (hL : L =ᶠ[𝓝 t] Q ∘ T)
    (hker : (fderiv ℂ L t).ker = ⊥) :
    LinearMap.det (fderiv ℂ T t : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) ≠ 0 := by sorry

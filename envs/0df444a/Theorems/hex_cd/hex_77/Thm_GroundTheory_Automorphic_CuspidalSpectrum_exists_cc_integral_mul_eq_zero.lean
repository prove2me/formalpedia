-- Prove2me | Theorems.hex_cd.hex_77.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_cc_integral_mul_eq_zero
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.exists_cc_integral_mul_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:51:11.347477+00:00
-- url     : https://prove2.me/theorems/cd77c138-329b-5642-a1b0-115d6f42b8ec
-- title:
--   Cuspidal Spectrum: exists cc integral mul eq zero
-- statement:
--   The Cuspidal Spectrum construction uses the exists cc integral mul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsMeasure.lean#L646-L674
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsMeasure.lean#L646-L674

import Mathlib
import Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm Reduction GroundTheory.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.CuspidalSpectrum.exists_cc_integral_mul_eq_zero (μ : Measure (normOneGL K 0)) [μ.IsHaarMeasure]
    (ν : Measure (archGroup K 0)) [ν.IsHaarMeasure]
    (U : Subgroup (AdelicGLn.integralFiniteGL K 0)) (κ : archGroup K 0 → ℂ) :
    ∃ (F₀ : CompactlySupportedContinuousMap (normOneGL K 0) ℂ) (c : ℝ), 0 < c ∧
      (∀ u ∈ U, ∀ x, F₀ (finOne K 0 u * x) = F₀ x) ∧
      ∀ Θ : normOneGL K 0 → ℂ, Continuous Θ → (∀ u ∈ U, ∀ x, Θ (x * finOne K 0 u) = Θ x) →
        ∫ x, F₀ x * Θ x ∂μ = c * ∫ a, κ a * Θ (archP K 0 a) ∂ν := by sorry

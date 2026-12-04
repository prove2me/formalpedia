-- Prove2me | Theorems.hex_8e.hex_95.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_smooth_approx
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.exists_smooth_approx
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:18:23.602501+00:00
-- url     : https://prove2.me/theorems/8e9545eb-e6fa-5d6f-a911-2f957ed52218
-- title:
--   Cuspidal Spectrum: exists smooth approx
-- statement:
--   The Cuspidal Spectrum construction uses the exists smooth approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SmoothingFinite.lean#L131-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SmoothingFinite.lean#L131-L237

import Mathlib
import Definitions.hex_67.hex_1e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Smoothing
import Definitions.hex_04.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SmoothingFinite
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.CuspidalSpectrum.exists_smooth_approx (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
    (ν : Measure (ArchUnits K n)) [ν.IsHaarMeasure]
    (g : CompactlySupportedContinuousMap (normOneGL K n) ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (U : Subgroup (AdelicGLn.integralFiniteGL K n))
      (hU : IsOpen (U : Set (AdelicGLn.integralFiniteGL K n)))
      (β : ArchMatrix K n → ℝ) (hβ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) β)
      (hβc : HasCompactSupport β)
      (hβu : tsupport β ⊆ range (Units.val : ArchUnits K n → ArchMatrix K n)),
      (∀ A, 0 ≤ β A) ∧
      ∫ x, ‖archConv ν hβ.continuous hβc hβu (finAvg U hU g) x - g x‖ ∂μ ≤ ε := by sorry

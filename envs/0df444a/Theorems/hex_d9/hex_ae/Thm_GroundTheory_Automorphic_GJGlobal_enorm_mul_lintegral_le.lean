-- Prove2me | Theorems.hex_d9.hex_ae.Thm_GroundTheory_Automorphic_GJGlobal_enorm_mul_lintegral_le
-- name    : GroundTheory.Automorphic.GJGlobal.enorm_mul_lintegral_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:57:34.789553+00:00
-- url     : https://prove2.me/theorems/d9ae1f46-a814-53b3-a7e8-e8387299eb64
-- title:
--   GJGlobal: enorm mul lintegral le
-- statement:
--   The GJGlobal construction uses the enorm mul lintegral le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalMellin.lean#L102-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalMellin.lean#L102-L129

import Mathlib
import Definitions.hex_6f.hex_23.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalHaar
import Definitions.hex_e3.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalMellin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Set ComplexConjugate
open scoped NumberField.AdeleRing ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open Reduction RightCosetSpace GroundTheory.Global
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
variable {φ₁ φ₂ Ξ : AdelicGLn.AdelicGL K n → ℂ}

theorem GroundTheory.Automorphic.GJGlobal.enorm_mul_lintegral_le (hφ₁ : Continuous φ₁) (hφ₁l : AutomorphicForm.IsLeftInvariant φ₁)
    (hΞ : Continuous Ξ) {B : ℝ → ℝ}
    (hB : ∀ (t : {r : ℝ // 0 < r}) (x y : AdelicGLn.AdelicGL K n), x ∈ normOneGL K n →
      y ∈ normOneGL K n →
      Summable (fun γ : GL (Fin n) K =>
        ‖Ξ (centralSection K n t * x⁻¹ * AdelicGLn.diagonal K n γ * y)‖) ∧
      ‖φ₂ x‖ * ‖φ₁ y‖ * ∑' γ : GL (Fin n) K,
        ‖Ξ (centralSection K n t * x⁻¹ * AdelicGLn.diagonal K n γ * y)‖ ≤ B t)
    (s : {r : ℝ // 0 < r}) (x : normOneGL K n) :
    ‖φ₂ (x : AdelicGLn.AdelicGL K n)‖ₑ *
        ∫⁻ y, ‖Ξ (centralSection K n s * (x : AdelicGLn.AdelicGL K n)⁻¹ *
          (y : AdelicGLn.AdelicGL K n))‖ₑ * ‖φ₁ (y : AdelicGLn.AdelicGL K n)‖ₑ ∂μ ≤
      ENNReal.ofReal (B s) * μ (fundamentalDomain (rationalGLOne K n)) := by sorry

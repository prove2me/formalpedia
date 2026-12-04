-- Prove2me | Theorems.hex_cc.hex_3b.Thm_GroundTheory_Automorphic_GJGlobal_matrixCoeff_centralSection_mul
-- name    : GroundTheory.Automorphic.GJGlobal.matrixCoeff_centralSection_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:54:00.531964+00:00
-- url     : https://prove2.me/theorems/cc3b9433-ac49-5b18-82c3-15f57935c274
-- title:
--   GJGlobal: matrix Coeff central Section mul
-- statement:
--   The GJGlobal construction uses the matrix Coeff central Section mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalMellin.lean#L275-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalMellin.lean#L275-L282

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

theorem GroundTheory.Automorphic.GJGlobal.matrixCoeff_centralSection_mul
    (hφ₁z : ∀ (s : {r : ℝ // 0 < r}) (x : AdelicGLn.AdelicGL K n), φ₁ (centralSection K n s * x) = φ₁ x)
    (s : {r : ℝ // 0 < r}) (g : AdelicGLn.AdelicGL K n) :
    matrixCoeff μ φ₁ φ₂ (centralSection K n s * g) = matrixCoeff μ φ₁ φ₂ g := by sorry

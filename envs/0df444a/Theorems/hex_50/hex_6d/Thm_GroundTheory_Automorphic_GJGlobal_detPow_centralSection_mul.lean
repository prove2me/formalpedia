-- Prove2me | Theorems.hex_50.hex_6d.Thm_GroundTheory_Automorphic_GJGlobal_detPow_centralSection_mul
-- name    : GroundTheory.Automorphic.GJGlobal.detPow_centralSection_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:53:28.611102+00:00
-- url     : https://prove2.me/theorems/506db0d2-68a2-5286-ae18-4e60a9bca218
-- title:
--   GJGlobal: det Pow central Section mul
-- statement:
--   The GJGlobal construction uses the det Pow central Section mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalMellin.lean#L284-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalMellin.lean#L284-L287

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

theorem GroundTheory.Automorphic.GJGlobal.detPow_centralSection_mul (hn : 0 < n) (s : {r : ℝ // 0 < r}) (y : normOneGL K n) (w : ℂ) :
    detPow (centralSection K n s * (y : AdelicGLn.AdelicGL K n)) w = ((s : ℝ) : ℂ) ^ w := by sorry

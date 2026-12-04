-- Prove2me | Theorems.hex_b6.hex_9c.Thm_GroundTheory_Automorphic_GJGlobal_lintegral_posRealMeasure
-- name    : GroundTheory.Automorphic.GJGlobal.lintegral_posRealMeasure
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:53:58.946721+00:00
-- url     : https://prove2.me/theorems/b69c4f9e-1503-5b83-b155-7c646a63e020
-- title:
--   GJGlobal: lintegral pos Real Measure
-- statement:
--   The GJGlobal construction uses the lintegral pos Real Measure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalMellin.lean#L67-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalMellin.lean#L67-L76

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

theorem GroundTheory.Automorphic.GJGlobal.lintegral_posRealMeasure (f : ℝ → ℝ≥0∞) :
    ∫⁻ t, f t ∂posRealMeasure = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal t⁻¹ * f t := by sorry

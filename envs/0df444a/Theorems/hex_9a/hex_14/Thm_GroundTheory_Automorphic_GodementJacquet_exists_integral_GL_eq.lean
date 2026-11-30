-- Prove2me | Theorems.hex_9a.hex_14.Thm_GroundTheory_Automorphic_GodementJacquet_exists_integral_GL_eq
-- name    : GroundTheory.Automorphic.GodementJacquet.exists_integral_GL_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:09:33.601145+00:00
-- url     : https://prove2.me/theorems/9a14ee4c-7807-5a13-8f32-deacffb683fb
-- title:
--   Godement Jacquet: exists integral GL eq
-- statement:
--   The Godement Jacquet construction uses the exists integral GL eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/IsAddHaarMeasureMatrixMeasureFinSq.lean#L401-L438
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/IsAddHaarMeasureMatrixMeasureFinSq.lean#L401-L438

import Mathlib
import Definitions.hex_46.hex_b0.Def_GroundTheory_AutomorphicForms_GL2_GJFEDefs
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Definitions.hex_9d.hex_42.Def_GroundTheory_AutomorphicForms_GL2_IsAddHaarMeasureMatrixMeasureFinSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal MeasureTheory Measure GJMatrix
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ}
variable [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)]
variable [MeasurableSpace F] [BorelSpace F]

theorem GroundTheory.Automorphic.GodementJacquet.exists_integral_GL_eq [NeZero m] (μ : Measure (GL (Fin m) F)) [μ.IsHaarMeasure]
    (μ₁ : Measure F) [μ₁.IsAddHaarMeasure] :
    ∃ κ : ℝ≥0, κ ≠ 0 ∧
      (∀ f : Matrix (Fin m) (Fin m) F → ℂ,
        ∫ g, f (g : Matrix (Fin m) (Fin m) F) * detPow g (m : ℂ) ∂μ =
          (κ : ℝ) • ∫ X, f X ∂matrixMeasure (n := Fin m) μ₁) ∧
      (∀ f : Matrix (Fin m) (Fin m) F → ℝ≥0∞, Measurable f →
        ∫⁻ g, f (g : Matrix (Fin m) (Fin m) F) * (detModulusPow g : ℝ≥0∞) ∂μ =
          κ * ∫⁻ X, f X ∂matrixMeasure (n := Fin m) μ₁) := by sorry

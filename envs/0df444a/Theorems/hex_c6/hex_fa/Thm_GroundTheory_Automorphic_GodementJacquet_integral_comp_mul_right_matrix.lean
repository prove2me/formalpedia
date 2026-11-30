-- Prove2me | Theorems.hex_c6.hex_fa.Thm_GroundTheory_Automorphic_GodementJacquet_integral_comp_mul_right_matrix
-- name    : GroundTheory.Automorphic.GodementJacquet.integral_comp_mul_right_matrix
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:09:28.027994+00:00
-- url     : https://prove2.me/theorems/c6fa012c-f96b-5d1f-ab85-0541635d3588
-- title:
--   Godement Jacquet: integral comp mul right matrix
-- statement:
--   The Godement Jacquet construction uses the integral comp mul right matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/IsAddHaarMeasureMatrixMeasureFinSq.lean#L283-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/IsAddHaarMeasureMatrixMeasureFinSq.lean#L283-L301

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

theorem GroundTheory.Automorphic.GodementJacquet.integral_comp_mul_right_matrix (μ₁ : Measure F) [μ₁.IsAddHaarMeasure] (y : GL (Fin m) F)
    (f : Matrix (Fin m) (Fin m) F → ℂ) :
    ∫ X, f (X * (y : Matrix (Fin m) (Fin m) F)) ∂matrixMeasure (n := Fin m) μ₁ =
      ((LocalField.modulus (y : Matrix (Fin m) (Fin m) F).det : ℝ) ^ m)⁻¹ •
        ∫ X, f X ∂matrixMeasure (n := Fin m) μ₁ := by sorry

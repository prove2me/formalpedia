-- Prove2me | Theorems.hex_a6.hex_a3.Thm_GroundTheory_Automorphic_GodementJacquet_integral_comp_linearEquiv
-- name    : GroundTheory.Automorphic.GodementJacquet.integral_comp_linearEquiv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:07:01.088316+00:00
-- url     : https://prove2.me/theorems/a6a36a93-d9f0-5082-84dc-98255bb9f08b
-- title:
--   Godement Jacquet: integral comp linear Equiv
-- statement:
--   The Godement Jacquet construction uses the integral comp linear Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/IsAddHaarMeasureMatrixMeasureFinSq.lean#L242-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/IsAddHaarMeasureMatrixMeasureFinSq.lean#L242-L260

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

theorem GroundTheory.Automorphic.GodementJacquet.integral_comp_linearEquiv {ι : Type*} [Fintype ι] (μ₀ : Measure (ι → F))
    [μ₀.IsAddHaarMeasure] (L : (ι → F) ≃ₗ[F] (ι → F)) (f : (ι → F) → ℂ) :
    ∫ x, f (L x) ∂μ₀ = ((distribHaarChar (ι → F) L : ℝ≥0) : ℝ)⁻¹ • ∫ x, f x ∂μ₀ := by sorry

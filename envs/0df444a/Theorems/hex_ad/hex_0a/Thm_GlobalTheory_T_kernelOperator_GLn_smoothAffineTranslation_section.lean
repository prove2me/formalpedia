-- Prove2me | Theorems.hex_ad.hex_0a.Thm_GlobalTheory_T_kernelOperator_GLn_smoothAffineTranslation_section
-- name    : GlobalTheory.T.kernelOperator_GLn_smoothAffineTranslation_section
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T19:20:49.548938+00:00
-- url     : https://prove2.me/theorems/ad0a862b-8749-5676-be47-e31b23778c24
-- title:
--   T: kernel Operator GLn smooth Affine Translation section
-- statement:
--   The T construction uses the kernel Operator GLn smooth Affine Translation section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelOperatorGLnSmoothAffineTranslationSectionStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelOperatorGLnSmoothAffineTranslationSectionStatement.lean#L8-L9

import Mathlib
import Definitions.hex_5b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelOperatorGLnSmoothAffineTranslationSection
import Mathlib
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnMatInfOfIsUnit
import Definitions.hex_40.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelOperatorGLnSmoothAffineTranslationSectionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.JSW GlobalTheory.JSW.MirCinf MeasureTheory
open scoped FourierTransform ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kernelOperator_GLn_smoothAffineTranslation_section : ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] (σ₀ : Fin n → Fin n → Cinf E) (L : Z →L[ℝ] (Fin n → Fin n → Cinf E)) (χ : Z → ℂ) (α : (Fin n → Fin n → Cinf E) → ℂ), ContDiff ℝ ∞ χ → HasCompactSupport χ → (∀ z ∈ tsupport χ, IsUnit (Matrix.of (σ₀ + L z))) → ContDiff ℝ ∞ α → HasCompactSupport α → tsupport α ⊆ {x | IsUnit (Matrix.of x)} → ∀ T : (GL (Fin n) (Cinf E) → ℂ) → Z → GL (Fin n) (Cinf E) → ℂ, IsKerOpInf T → IsKerOpInf (fun W z g => χ z * T (smoothMatInf α W) z (g * (toGLInf (Matrix.of (σ₀ + L z)))⁻¹)) := by sorry

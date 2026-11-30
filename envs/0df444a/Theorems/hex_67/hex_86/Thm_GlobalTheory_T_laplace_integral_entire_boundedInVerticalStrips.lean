-- Prove2me | Theorems.hex_67.hex_86.Thm_GlobalTheory_T_laplace_integral_entire_boundedInVerticalStrips
-- name    : GlobalTheory.T.laplace_integral_entire_boundedInVerticalStrips
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T20:51:01.928886+00:00
-- url     : https://prove2.me/theorems/6786376f-825b-4c16-9f59-1d13d4b3753a
-- title:
--   T: laplace integral entire bounded In Vertical Strips
-- statement:
--   The T construction uses the laplace integral entire bounded In Vertical Strips property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaplaceIntegralEntireBoundedInVerticalStripsStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaplaceIntegralEntireBoundedInVerticalStripsStatement.lean#L9-L10

import Mathlib
import Definitions.hex_ea.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaplaceIntegralEntireBoundedInVerticalStrips
import Mathlib
import Definitions.hex_2d.hex_8c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CompletedLStripBounds
import Definitions.hex_a6.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormWt
import Definitions.hex_48.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussZero
import Definitions.hex_ef.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaplaceIntegralEntireBoundedInVerticalStripsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.laplace_integral_entire_boundedInVerticalStrips : ∀ {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α) (ℓ : α → ℝ) (g : α → ℂ), Measurable ℓ → MeasureTheory.AEStronglyMeasurable g μ → (∀ᵐ x ∂μ, 0 ≤ ℓ x) → (∀ σ : ℝ, MeasureTheory.Integrable (fun x => ‖g x‖ * Real.exp (σ * ℓ x)) μ) → Differentiable ℂ (fun s : ℂ => ∫ x, g x * Complex.exp (s * (ℓ x : ℂ)) ∂μ) ∧ GlobalTheory.IndefiniteRowSideFullHecke.CompletedLStripBounds.BoundedInStrips (fun s : ℂ => ∫ x, g x * Complex.exp (s * (ℓ x : ℂ)) ∂μ) := by sorry

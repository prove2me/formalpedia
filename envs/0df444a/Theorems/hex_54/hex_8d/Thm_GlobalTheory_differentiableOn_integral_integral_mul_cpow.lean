-- Prove2me | Theorems.hex_54.hex_8d.Thm_GlobalTheory_differentiableOn_integral_integral_mul_cpow
-- name    : GlobalTheory.differentiableOn_integral_integral_mul_cpow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:20:43.501246+00:00
-- url     : https://prove2.me/theorems/548d8912-1473-4253-b7f0-4a2ff216cf3b
-- title:
--   Global Theory: differentiable On integral integral mul cpow
-- statement:
--   The Global Theory construction uses the differentiable On integral integral mul cpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicParameterIntegral.lean#L30-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicParameterIntegral.lean#L30-L100

import Mathlib
import Definitions.hex_69.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicParameterIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory

theorem GlobalTheory.differentiableOn_integral_integral_mul_cpow {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μK : Measure α) [IsFiniteMeasure μK] (μ : Measure β) [SFinite μ]
    (A : α → β → ℂ) (a : β → ℝ) (ha : Measurable a) (hpos : ∀ l, 0 < a l)
    (hA : AEStronglyMeasurable (Function.uncurry A) (μK.prod μ))
    (g : β → ℝ) (hg : ∀ s : ℝ, 1 < s → Integrable (fun l => g l * a l ^ s) μ)
    (hAg : ∀ k l, ‖A k l‖ ≤ g l) :
    DifferentiableOn ℂ (fun z : ℂ => ∫ k, ∫ l, A k l * ((a l : ℝ) : ℂ) ^ z ∂μ ∂μK)
      {z : ℂ | 1 < z.re} := by sorry

-- Prove2me | Theorems.hex_c7.hex_04.Thm_GlobalTheory_differentiableOn_integral_of_bounded_holomorphic
-- name    : GlobalTheory.differentiableOn_integral_of_bounded_holomorphic
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:20:39.502409+00:00
-- url     : https://prove2.me/theorems/c7042e82-fc56-461e-ab94-2c5468bea4b9
-- title:
--   Global Theory: differentiable On integral of bounded holomorphic
-- statement:
--   The Global Theory construction uses the differentiable On integral of bounded holomorphic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicParamIntegral.lean#L6-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicParamIntegral.lean#L6-L67

import Mathlib
import Definitions.hex_4b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicParamIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory

theorem GlobalTheory.differentiableOn_integral_of_bounded_holomorphic {X : Type} [MeasurableSpace X]
    (ρ : Measure X) [IsFiniteMeasure ρ] (F : ℂ → X → ℂ) (s₀ : ℂ) (r M : ℝ)
    (hmeas : ∀ s ∈ Metric.ball s₀ r, AEStronglyMeasurable (F s) ρ)
    (hdiff : ∀ x, DifferentiableOn ℂ (fun s => F s x) (Metric.ball s₀ r))
    (hbd : ∀ s ∈ Metric.ball s₀ r, ∀ x, ‖F s x‖ ≤ M) :
    DifferentiableOn ℂ (fun s => ∫ x, F s x ∂ρ) (Metric.ball s₀ r) := by sorry

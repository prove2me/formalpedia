-- Prove2me | Theorems.hex_b9.hex_62.Thm_GlobalTheory_measurable_on_ball_of_measurable_near_center
-- name    : GlobalTheory.measurable_on_ball_of_measurable_near_center
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:33:35.605421+00:00
-- url     : https://prove2.me/theorems/b96275fe-3830-4973-b59b-77580152d7ca
-- title:
--   Global Theory: measurable on ball of measurable near center
-- statement:
--   The Global Theory construction uses the measurable on ball of measurable near center property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurableMeromorphicContinuation.lean#L53-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurableMeromorphicContinuation.lean#L53-L74

import Mathlib
import Definitions.hex_10.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableMeromorphicContinuation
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

theorem GlobalTheory.measurable_on_ball_of_measurable_near_center {X : Type} [MeasurableSpace X]
    (F : ℂ → X → ℂ) (c : ℂ) (ρ δ : ℝ) (hδ : 0 < δ)
    (hdiff : ∀ g, DifferentiableOn ℂ (F · g) (Metric.ball c ρ))
    (hmeas : ∀ s ∈ Metric.ball c δ, Measurable (F s)) :
    ∀ z ∈ Metric.ball c ρ, Measurable (F z) := by sorry

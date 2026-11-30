-- Prove2me | Theorems.hex_c4.hex_6d.Thm_GlobalTheory_integral_eq_tsum_of_const_on_partition_measure_one
-- name    : GlobalTheory.integral_eq_tsum_of_const_on_partition_measure_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:28:25.268739+00:00
-- url     : https://prove2.me/theorems/c46d3fbd-5194-5b79-822f-2638d9e5892b
-- title:
--   Global Theory: integral eq tsum of const on partition measure one
-- statement:
--   The Global Theory construction uses the integral eq tsum of const on partition measure one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralPiecewiseConstant.lean#L6-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralPiecewiseConstant.lean#L6-L25

import Mathlib
import Definitions.hex_de.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPiecewiseConstant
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

theorem GlobalTheory.integral_eq_tsum_of_const_on_partition_measure_one :
    ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) {ι : Type} [Countable ι] (S : ι → Set X),
    (∀ k, MeasurableSet (S k)) → Pairwise (Function.onFun Disjoint S) → (∀ x, ∃ k, x ∈ S k) → (∀ k, μ (S k) = 1) →
    ∀ (g : ι → ℂ), Summable (fun k => ‖g k‖) → ∀ f : X → ℂ, (∀ k, ∀ x ∈ S k, f x = g k) →
    ∫ x, f x ∂μ = ∑' k, g k := by sorry

-- Prove2me | Theorems.hex_8b.hex_3e.Thm_GlobalTheory_T_measurable_meromorphic_continuation
-- name    : GlobalTheory.T.measurable_meromorphic_continuation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:31:29.78227+00:00
-- url     : https://prove2.me/theorems/8b3e054f-08df-518f-b7c5-0c5d17102082
-- title:
--   T: measurable meromorphic continuation
-- statement:
--   The T construction uses the measurable meromorphic continuation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurableMeromorphicContinuationStatement.lean#L6-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurableMeromorphicContinuationStatement.lean#L6-L10

import Mathlib
import Definitions.hex_10.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableMeromorphicContinuation
import Mathlib
import Definitions.hex_09.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableMeromorphicContinuationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.measurable_meromorphic_continuation : ∀ {X : Type} [MeasurableSpace X] (Eis : ℂ → X → ℂ) (c : ℝ),
    (∀ s₀ : ℂ, ∃ (k : ℕ) (U : Set ℂ) (Hol : ℂ → X → ℂ), U ∈ 𝓝 s₀ ∧
      (∀ s ∈ U, s ≠ s₀ → ∀ g, Hol s g = (s - s₀) ^ k * Eis s g) ∧ ∀ g, DifferentiableOn ℂ (Hol · g) U) →
    (∀ s : ℂ, c < s.re → Measurable (Eis s)) → ∀ s₀ : ℂ, ∀ᶠ s in 𝓝[≠] s₀, Measurable (Eis s) := by sorry

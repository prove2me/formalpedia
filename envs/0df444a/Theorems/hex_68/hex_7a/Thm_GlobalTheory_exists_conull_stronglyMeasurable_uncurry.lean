-- Prove2me | Theorems.hex_68.hex_7a.Thm_GlobalTheory_exists_conull_stronglyMeasurable_uncurry
-- name    : GlobalTheory.exists_conull_stronglyMeasurable_uncurry
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:20:33.893276+00:00
-- url     : https://prove2.me/theorems/687a1a61-4d50-4c84-ac9c-8f9d80246772
-- title:
--   Global Theory: exists conull strongly Measurable uncurry
-- statement:
--   The Global Theory construction uses the exists conull strongly Measurable uncurry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDerivAtIntegralDominatedFamily.lean#L25-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDerivAtIntegralDominatedFamily.lean#L25-L62

import Mathlib
import Definitions.hex_a2.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtIntegralDominatedFamily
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
open Set Filter Topology

theorem GlobalTheory.exists_conull_stronglyMeasurable_uncurry {α : Type} [MeasurableSpace α] (μ : Measure α)
    (F : ℝ → α → ℂ) (hc : ∀ x, Continuous fun r => F r x)
    (hm : ∀ s, AEStronglyMeasurable (F s) μ) :
    ∃ N : Set α, (∀ᵐ x ∂μ, x ∈ N) ∧
      StronglyMeasurable (Function.uncurry fun s x => N.indicator (F s) x) := by sorry

-- Prove2me | Theorems.hex_c1.hex_f2.Thm_UpperTheory_integrable_and_continuous_mellinIntegral_of_rapidDecay
-- name    : UpperTheory.integrable_and_continuous_mellinIntegral_of_rapidDecay
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:31:35.917674+00:00
-- url     : https://prove2.me/theorems/c1f20cff-62d2-4ba6-98a9-63b5885b1299
-- title:
--   Upper Theory: integrable and continuous mellin Integral of rapid Decay
-- statement:
--   The Upper Theory construction uses the integrable and continuous mellin Integral of rapid Decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/IntegrableAndContinuousMellinIntegralOfRapidDeca.lean#L63-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/IntegrableAndContinuousMellinIntegralOfRapidDeca.lean#L63-L118

import Mathlib
import Definitions.hex_3b.hex_19.Def_Development_AutomorphicArithmetic_WhittakerHecke_IntegrableAndContinuousMellinIntegralOfRapidDeca
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set

theorem UpperTheory.integrable_and_continuous_mellinIntegral_of_rapidDecay :
    ∀ (W : ℝ → ℝ → ℂ) (c : ℝ → ℂ) (k : ℕ) (s : ℂ),
        ContinuousOn (fun p : ℝ × ℝ => W p.1 p.2) (({0}ᶜ : Set ℝ) ×ˢ Set.univ) →
        ContinuousOn c ({0}ᶜ : Set ℝ) → (∀ y, ‖c y‖ = 1) →
        (∀ r : ℕ, ∃ B : ℝ, ∀ y t, y ≠ 0 → ‖W y t‖ ≤ B * ((1 + |y|) ^ r)⁻¹) →
        1 - (k : ℝ) < s.re →
        (∀ t, MeasureTheory.Integrable fun y : ℝ => W y t * c y * (y : ℂ) ^ k * ((|y| : ℝ) : ℂ) ^ (s - 2)) ∧
        Continuous fun t => ∫ y : ℝ, W y t * c y * (y : ℂ) ^ k * ((|y| : ℝ) : ℂ) ^ (s - 2) := by sorry

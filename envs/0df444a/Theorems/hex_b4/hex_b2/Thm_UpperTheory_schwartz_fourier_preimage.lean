-- Prove2me | Theorems.hex_b4.hex_b2.Thm_UpperTheory_schwartz_fourier_preimage
-- name    : UpperTheory.schwartz_fourier_preimage
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:22:51.73581+00:00
-- url     : https://prove2.me/theorems/b4b29e96-c541-4b14-80af-c3cb4d33299d
-- title:
--   Upper Theory: schwartz fourier preimage
-- statement:
--   The Upper Theory construction uses the schwartz fourier preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/SchwartzFourierPreimage.lean#L6-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/SchwartzFourierPreimage.lean#L6-L46

import Mathlib
import Definitions.hex_20.hex_ec.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBDefs
import Definitions.hex_68.hex_38.Def_Development_AutomorphicArithmetic_DivisorFrames_SchwartzFourierPreimage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB
open scoped FourierTransform SchwartzMap

theorem UpperTheory.schwartz_fourier_preimage :
    ∀ {J : Type} [Fintype J] (β : (J → ℂ) → ℂ), ContDiff ℝ (⊤ : ℕ∞) β → HasCompactSupport β →
        ∃ h : (J → ℂ) → ℂ, Continuous h ∧ (∀ N : ℕ, Integrable fun v => (1 + ‖v‖) ^ N * ‖h v‖) ∧ ∀ x, FT h (-x) = β x := by sorry

-- Prove2me | Theorems.hex_99.hex_2a.Thm_UpperTheory_exists_test_fourier_nonvanishing
-- name    : UpperTheory.exists_test_fourier_nonvanishing
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:25:46.155872+00:00
-- url     : https://prove2.me/theorems/992aced5-f9ca-4a5b-9faf-9ec05f137dfe
-- title:
--   Upper Theory: exists test fourier nonvanishing
-- statement:
--   The Upper Theory construction uses the exists test fourier nonvanishing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsTestFourierNonvanishing.lean#L86-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsTestFourierNonvanishing.lean#L86-L129

import Mathlib
import Definitions.hex_20.hex_ec.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBDefs
import Definitions.hex_d1.hex_f2.Def_Development_AutomorphicArithmetic_DivisorFrames_GaussianFourierConjPower
import Definitions.hex_3c.hex_31.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsTestFourierNonvanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB

theorem UpperTheory.exists_test_fourier_nonvanishing :
    ∀ {ι : Type} [Fintype ι] (κ : ι → ℤ) (e : ℕ), (∀ w, 2 * (e : ℤ) < κ w) → ∃ h : (ι → ℂ) → ℂ, Integrable h ∧
        Integrable (fun s => h s * wt κ e s) ∧ Integrable (fun y => FT h y * dwt κ e y) ∧ ∫ s, h s * wt κ e s ≠ 0 := by sorry

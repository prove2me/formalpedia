-- Prove2me | Theorems.hex_69.hex_f1.Thm_GlobalTheory_ZeroDetect_zero_detect
-- name    : GlobalTheory.ZeroDetect.zero_detect
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:12:12.391242+00:00
-- url     : https://prove2.me/theorems/69f16f67-8429-4180-b40e-dbb8b6e205f2
-- title:
--   Zero Detect: zero detect
-- statement:
--   The Zero Detect construction uses the zero detect property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SumTruncConv.lean#L108-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SumTruncConv.lean#L108-L222

import Mathlib
import Definitions.hex_4a.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LFunctionEqTsumOfOneLt
import Definitions.hex_a7.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SumTruncConv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory
open GlobalTheory GlobalTheory.ZeroDetect
open Complex DirichletCharacter ArithmeticFunction MeasureTheory

theorem GlobalTheory.ZeroDetect.zero_detect : ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q →
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → q ≤ Q → ∀ ρ : ℂ,
    1 - 1 / 400 ≤ ρ.re → |ρ.im| ≤ Q → LFunction χ ρ = 0 →
    (1 / 2 : ℝ) ≤ ‖∑ n ∈ Finset.Ioc (Q ^ 3) (Q ^ 6),
      ((∑ d ∈ n.divisors.filter (fun d => d ≤ Q ^ 3), (moebius d : ℤ) : ℤ) : ℂ) *
        χ (n : ZMod q) * (n : ℂ) ^ (-ρ)‖ := by sorry

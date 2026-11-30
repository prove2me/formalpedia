-- Prove2me | Theorems.hex_60.hex_00.Thm_GlobalTheory_HookKill_hookFl_pw_mul_eq_zero
-- name    : GlobalTheory.HookKill.hookFl_pw_mul_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:37:57.117207+00:00
-- url     : https://prove2.me/theorems/6000dd39-8917-4e61-a760-640295dfc8ce
-- title:
--   Hook Kill: hook Fl pw mul eq zero
-- statement:
--   The Hook Kill construction uses the hook Fl pw mul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookFunctionalPowerSumOther.lean#L224-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookFunctionalPowerSumOther.lean#L224-L251

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_9e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSumOther
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.HookKill

theorem GlobalTheory.HookKill.hookFl_pw_mul_eq_zero (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (τ τ'' : ι) (k k' : ℕ)
    (G : MvPolynomial (ι × Fin N) ℝ) (hk : 1 ≤ k) (hkN : k ≤ N) (hk' : 1 ≤ k')
    (hne : (τ'', k') ≠ (τ, k)) : hookFl τ k (pw N τ'' k' * G) = 0 := by sorry

-- Prove2me | Theorems.hex_5d.hex_76.Thm_GlobalTheory_HookKill_down_rho
-- name    : GlobalTheory.HookKill.down_rho
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:38:36.518144+00:00
-- url     : https://prove2.me/theorems/5d76d1cf-4d19-41c7-9829-cdfab8781ff9
-- title:
--   Hook Kill: down rho
-- statement:
--   The Hook Kill construction uses the down rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookFunctionalPowerSumOther.lean#L107-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookFunctionalPowerSumOther.lean#L107-L119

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
variable {N : ℕ} (B : (Fin N → ℕ) → ℝ)
  (hB : ∀ (m : Fin N → ℕ) (π : Equiv.Perm (Fin N)), B (m ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℝ) * B m)
include hB

theorem GlobalTheory.HookKill.down_rho (k : ℕ) (hk : 1 ≤ k) :
    (∑ c : Fin N, if k ≤ rho N c then B (Function.update (rho N) c (rho N c - k)) else 0) = 0 := by sorry

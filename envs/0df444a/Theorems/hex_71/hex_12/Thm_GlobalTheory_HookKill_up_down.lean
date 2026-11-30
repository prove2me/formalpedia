-- Prove2me | Theorems.hex_71.hex_12.Thm_GlobalTheory_HookKill_up_down
-- name    : GlobalTheory.HookKill.up_down
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:37:07.913896+00:00
-- url     : https://prove2.me/theorems/71125510-77aa-49cd-8597-fe8cd8b42b5b
-- title:
--   Hook Kill: up down
-- statement:
--   The Hook Kill construction uses the up down property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookFunctionalPowerSumOther.lean#L165-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookFunctionalPowerSumOther.lean#L165-L220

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

theorem GlobalTheory.HookKill.up_down (k k' : ℕ) (hkN : k ≤ N) (hk' : 1 ≤ k') (hne : k' ≠ k) :
    (∑ i : Fin N, ∑ c : Fin N, if k' ≤ Function.update (rho N) i (rho N i + k) c then
      B (Function.update (Function.update (rho N) i (rho N i + k)) c
        (Function.update (rho N) i (rho N i + k) c - k')) else 0) = 0 := by sorry

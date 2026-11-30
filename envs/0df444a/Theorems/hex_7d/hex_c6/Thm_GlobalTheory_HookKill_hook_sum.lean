-- Prove2me | Theorems.hex_7d.hex_c6.Thm_GlobalTheory_HookKill_hook_sum
-- name    : GlobalTheory.HookKill.hook_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:37:20.769872+00:00
-- url     : https://prove2.me/theorems/7dc6a51e-c85f-406c-bf11-9d020714a0e4
-- title:
--   Hook Kill: hook sum
-- statement:
--   The Hook Kill construction uses the hook sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookFunctionalPowerSumOther.lean#L121-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookFunctionalPowerSumOther.lean#L121-L163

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

theorem GlobalTheory.HookKill.hook_sum (k : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) :
    ∑ r ∈ range k, (-1 : ℝ) ^ r * B (hookRho N k r)
      = ∑ i : Fin N, B (Function.update (rho N) i (rho N i + k)) := by sorry

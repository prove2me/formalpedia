-- Prove2me | Theorems.hex_71.hex_4f.Thm_GlobalTheory_HookKill_alt_swap
-- name    : GlobalTheory.HookKill.alt_swap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:21:14.581265+00:00
-- url     : https://prove2.me/theorems/714f7451-b1a0-5c21-a07b-874130df6c7d
-- title:
--   Hook Kill: alt swap
-- statement:
--   The Hook Kill construction uses the alt swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookFunctionalPowerSumOther.lean#L91-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookFunctionalPowerSumOther.lean#L91-L93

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

theorem GlobalTheory.HookKill.alt_swap (m : Fin N → ℕ) {a b : Fin N} (hab : a ≠ b) :
    B (m ∘ Equiv.swap a b) = - B m := by sorry

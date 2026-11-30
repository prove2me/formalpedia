-- Prove2me | Theorems.hex_b8.hex_5e.Thm_GlobalTheory_lieSlope_numerical_end
-- name    : GlobalTheory.lieSlope_numerical_end
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:33:16.883795+00:00
-- url     : https://prove2.me/theorems/b85ef5c6-ee21-481c-b469-b7f1a0ef1a47
-- title:
--   Global Theory: lie Slope numerical end
-- statement:
--   The Global Theory construction uses the lie Slope numerical end property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogHeightBoundFromInequality.lean#L6-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogHeightBoundFromInequality.lean#L6-L56

import Mathlib
import Definitions.hex_5a.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogHeightBoundFromInequality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
open GlobalTheory

theorem GlobalTheory.lieSlope_numerical_end : ∀ (g : ℕ) (C' : ℝ), 0 ≤ C' → ∃ C : ℝ, ∀ h s : ℝ, 0 ≤ h → (∀ n' : ℕ, 2 ≤ n' → Even n' → ((n' : ℝ) + 1) * (-h / 2 - (g / 4) * Real.log (2 * Real.pi)) ≤ -((n' : ℝ) * (n' + 1) / 2) * s + ((n' : ℝ) * (n' + 1) / 4) * Real.log (Real.exp 1 * (4 * n') * n') + ((n' : ℝ) + 1) * (1 / 2 + Real.log (Nat.factorial g) / 2 + (g / 2) * Real.log (4 * n') + g * C' + (g / 2) * Real.log (2 + h))) → s ≤ Real.log (2 + h) + C := by sorry

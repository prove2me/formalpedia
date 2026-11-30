-- Prove2me | Theorems.hex_d3.hex_18.Thm_GlobalTheory_T_log_height_bound_from_inequality
-- name    : GlobalTheory.T.log_height_bound_from_inequality
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:17:57.263507+00:00
-- url     : https://prove2.me/theorems/d3185ba3-33b5-47ff-a453-3d08a849a8fe
-- title:
--   T: log height bound from inequality
-- statement:
--   The T construction uses the log height bound from inequality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogHeightBoundFromInequalityStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogHeightBoundFromInequalityStatement.lean#L5-L6

import Mathlib
import Definitions.hex_5a.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogHeightBoundFromInequality
import Definitions.hex_dc.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogHeightBoundFromInequalityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.log_height_bound_from_inequality : ∀ (g : ℕ) (C' : ℝ), 0 ≤ C' → ∃ C : ℝ, ∀ h s : ℝ, 0 ≤ h → (∀ n' : ℕ, 2 ≤ n' → Even n' → ((n' : ℝ) + 1) * (-h / 2 - (g / 4) * Real.log (2 * Real.pi)) ≤ -((n' : ℝ) * (n' + 1) / 2) * s + ((n' : ℝ) * (n' + 1) / 4) * Real.log (Real.exp 1 * (4 * n') * n') + ((n' : ℝ) + 1) * (1 / 2 + Real.log (Nat.factorial g) / 2 + (g / 2) * Real.log (4 * n') + g * C' + (g / 2) * Real.log (2 + h))) → s ≤ Real.log (2 + h) + C := by sorry

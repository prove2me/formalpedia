-- Prove2me | Theorems.hex_84.hex_21.Thm_GlobalTheory_T_log_norm_sq_gradient_identity
-- name    : GlobalTheory.T.log_norm_sq_gradient_identity
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:29:47.08135+00:00
-- url     : https://prove2.me/theorems/8421845e-1b45-432d-8e72-5c0c7eb2e463
-- title:
--   T: log norm sq gradient identity
-- statement:
--   The T construction uses the log norm sq gradient identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogNormSqGradientIdentityStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogNormSqGradientIdentityStatement.lean#L5-L6

import Mathlib
import Definitions.hex_bf.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSqGradientIdentity
import Mathlib
import Definitions.hex_fc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSqGradientIdentityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.log_norm_sq_gradient_identity : ∀ {e : ℕ} (k : Fin e) (z : Fin e → ℂ), z k ≠ 0 → DifferentiableAt ℝ (fun y : Fin e → ℂ => Real.log (‖y k‖ ^ 2)) z ∧ ∀ w : Fin e → ℂ, (fderiv ℝ (fun y : Fin e → ℂ => Real.log (‖y k‖ ^ 2)) z w) ^ 2 + (fderiv ℝ (fun y : Fin e → ℂ => Real.log (‖y k‖ ^ 2)) z (Complex.I • w)) ^ 2 = 4 * ‖w k‖ ^ 2 / ‖z k‖ ^ 2 := by sorry

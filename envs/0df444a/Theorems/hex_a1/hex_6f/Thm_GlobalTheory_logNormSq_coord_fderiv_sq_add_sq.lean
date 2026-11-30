-- Prove2me | Theorems.hex_a1.hex_6f.Thm_GlobalTheory_logNormSq_coord_fderiv_sq_add_sq
-- name    : GlobalTheory.logNormSq_coord_fderiv_sq_add_sq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:33:24.341376+00:00
-- url     : https://prove2.me/theorems/a16fd170-4af6-4b3b-8880-6ad7a7b50c74
-- title:
--   Global Theory: log Norm Sq coord fderiv sq add sq
-- statement:
--   The Global Theory construction uses the log Norm Sq coord fderiv sq add sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogNormSqGradientIdentity.lean#L7-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogNormSqGradientIdentity.lean#L7-L35

import Mathlib
import Definitions.hex_bf.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSqGradientIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Complex

theorem GlobalTheory.logNormSq_coord_fderiv_sq_add_sq :
    ∀ {e : ℕ} (k : Fin e) (z : Fin e → ℂ), z k ≠ 0 →
      DifferentiableAt ℝ (fun y : Fin e → ℂ => Real.log (‖y k‖ ^ 2)) z ∧
      ∀ w : Fin e → ℂ,
        (fderiv ℝ (fun y : Fin e → ℂ => Real.log (‖y k‖ ^ 2)) z w) ^ 2 +
          (fderiv ℝ (fun y : Fin e → ℂ => Real.log (‖y k‖ ^ 2)) z (Complex.I • w)) ^ 2 =
            4 * ‖w k‖ ^ 2 / ‖z k‖ ^ 2 := by sorry

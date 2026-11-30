-- Prove2me | Theorems.hex_51.hex_23.Thm_UpperTheory_padic_log_sum_eq_archimedean
-- name    : UpperTheory.padic_log_sum_eq_archimedean
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:32:19.305214+00:00
-- url     : https://prove2.me/theorems/5123a14b-3b3e-5304-8449-61d0dbed3f55
-- title:
--   Upper Theory: padic log sum eq archimedean
-- statement:
--   The Upper Theory construction uses the padic log sum eq archimedean property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/PadicLogSumEqArchimedean.lean#L43-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/PadicLogSumEqArchimedean.lean#L43-L61

import Mathlib
import Definitions.hex_61.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicProductFormulaStatement
import Definitions.hex_83.hex_c6.Def_Development_AutomorphicArithmetic_DivisorFrames_PadicLogSumEqArchimedean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField

theorem UpperTheory.padic_log_sum_eq_archimedean :
    ∀ (K : Type) [Field K] [NumberField K] (b : K) (t : ℝ), b ≠ 0 → (∑ᶠ p : ℕ, @dite ℝ p.Prime (Classical.propDecidable _) (fun hp => (haveI : Fact p.Prime := ⟨hp⟩; ∑ᶠ j : K →+* ℂ_[p], -(t * Real.log ‖j b‖))) fun _ => 0) = t * ∑ τ : K →+* ℂ, Real.log ‖τ b‖ := by sorry

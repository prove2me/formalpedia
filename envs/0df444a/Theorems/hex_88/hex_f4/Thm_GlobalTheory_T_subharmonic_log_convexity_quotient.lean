-- Prove2me | Theorems.hex_88.hex_f4.Thm_GlobalTheory_T_subharmonic_log_convexity_quotient
-- name    : GlobalTheory.T.subharmonic_log_convexity_quotient
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:37:07.342811+00:00
-- url     : https://prove2.me/theorems/88f44c10-4e7d-4b48-86cf-5d5208e8d4fb
-- title:
--   T: subharmonic log convexity quotient
-- statement:
--   The T construction uses the subharmonic log convexity quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubharmonicLogConvexityQuotientStatement.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubharmonicLogConvexityQuotientStatement.lean#L7-L11

import Mathlib
import Definitions.hex_5f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubharmonicLogConvexityQuotient
import Mathlib
import Definitions.hex_9e.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_EventuallyDifferentiableAtOfContDiffAtTwo
import Definitions.hex_b2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubharmonicLogConvexityQuotientStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.subharmonic_log_convexity_quotient : ∀ (g : ℝ → ℝ) (δ c : ℝ), 0 < δ → ContDiffOn ℝ 2 g (Set.Ioo 0 δ) →
    (∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < δ → -c ≤ (GlobalTheory.leviForm (fun z : ℂ => g ‖z‖) w 1 1).re) →
    ∀ t t₁ : ℝ, 0 < t → t < t₁ → t₁ < δ →
      t * deriv g t + 2 * c * t ^ 2 ≤ (g t₁ + c * t₁ ^ 2 - (g t + c * t ^ 2)) / Real.log (t₁ / t) := by sorry

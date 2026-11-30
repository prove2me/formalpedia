-- Prove2me | Theorems.hex_d2.hex_a5.Thm_GlobalTheory_smooth_polydisc_value_fderiv_bound
-- name    : GlobalTheory.smooth_polydisc_value_fderiv_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:41:26.373041+00:00
-- url     : https://prove2.me/theorems/d2a5919c-111a-509b-9e8c-023adac55866
-- title:
--   Global Theory: smooth polydisc value fderiv bound
-- statement:
--   The Global Theory construction uses the smooth polydisc value fderiv bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothBoundedGradientOnHalfBall.lean#L17-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothBoundedGradientOnHalfBall.lean#L17-L51

import Mathlib
import Definitions.hex_a6.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothBoundedGradientOnHalfBall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff
open GlobalTheory

theorem GlobalTheory.smooth_polydisc_value_fderiv_bound :
    ∀ {e : ℕ} (f : (Fin e → ℂ) → ℝ), ContDiffOn ℝ ∞ f (Metric.ball (0 : Fin e → ℂ) 1) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Metric.closedBall (0 : Fin e → ℂ) (1 / 2), |f z| ≤ C ∧
        ∀ w : Fin e → ℂ, (fderiv ℝ f z w) ^ 2 + (fderiv ℝ f z (Complex.I • w)) ^ 2 ≤
          C * ∑ k, ‖w k‖ ^ 2 := by sorry

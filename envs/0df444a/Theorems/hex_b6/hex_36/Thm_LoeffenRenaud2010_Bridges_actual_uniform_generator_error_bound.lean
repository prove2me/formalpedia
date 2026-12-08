-- Prove2me | Theorems.hex_b6.hex_36.Thm_LoeffenRenaud2010_Bridges_actual_uniform_generator_error_bound
-- name    : LoeffenRenaud2010.Bridges.actual_uniform_generator_error_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T15:23:43.993601+00:00
-- url     : https://prove2.me/theorems/b636b9de-0223-5a5f-bf7c-6111e5a91514
-- title:
--   Uniform value and second derivative errors control the jump residual
-- statement:
--   Use the mean value theorem twice on short marks and the value bound on long negative jumps.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal ContDiff
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_uniform_generator_error_bound (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (ε B : ℝ) (hε : 0 ≤ ε)
    (h₀ : ∀ t ≤ B, |g t| ≤ ε)
    (h₂ : ∀ t ≤ B, |deriv (deriv g) t| ≤ ε) :
    ∀ x ≤ B, ∀ y < 0,
      ‖SpectrallyNegativeLevy.generatorIntegrand g x y‖ ≤ 2*ε*min 1 (y^2) := by
  sorry

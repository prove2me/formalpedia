-- Prove2me | Theorems.hex_be.hex_6a.Thm_AvramDividend_Classical_exists_contDiff_two_log_on_Ici
-- name    : AvramDividend.Classical.exists_contDiff_two_log_on_Ici
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:28:13.856182+00:00
-- url     : https://prove2.me/theorems/be6a7f1b-c4a0-5e4c-ae32-9fe32f633ee4
-- title:
--   Globally C² logarithmic extension on a positive half-line
-- statement:
--   Blend the positive constant a and the identity using the smooth transition χ(x)=smoothTransition(2x/a−1). The blend is positive everywhere: for x≤0 the transition vanishes, while for x>0 it is a convex combination of two positive numbers. It equals x on x≥a. Composing the blend with log gives a globally C² function that agrees exactly with log on [a,∞). This construction allows the StochLean C² composition theorem to be used without requiring the logarithm to be smooth at zero.
-- source:
--   Smooth cutoff construction for Avram Proposition 4(i); Mathlib Real.smoothTransition and ContDiff.log at the mission-pinned revision.

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
open Set

theorem AvramDividend.Classical.exists_contDiff_two_log_on_Ici (a : ℝ) (ha : 0 < a) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ ∀ x : ℝ, a ≤ x → f x = Real.log x := by sorry

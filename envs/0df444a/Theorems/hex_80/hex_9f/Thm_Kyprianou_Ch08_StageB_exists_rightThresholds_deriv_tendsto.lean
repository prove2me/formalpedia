-- Prove2me | Theorems.hex_80.hex_9f.Thm_Kyprianou_Ch08_StageB_exists_rightThresholds_deriv_tendsto
-- name    : Kyprianou.Ch08.StageB.exists_rightThresholds_deriv_tendsto
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:13:57.463295+00:00
-- url     : https://prove2.me/theorems/809fb0a1-fc3d-511e-8b5a-a84a037cd14b
-- title:
--   Approximation of a right derivative by ordinary derivatives
-- statement:
--   Let a real function be continuous on the closed right ray from a and differentiable on the open right ray. If it has a right derivative at a, then there are interior thresholds in every interval from a to a plus the reciprocal of n+1 for which the ordinary derivatives converge to that right derivative. No continuity of the ordinary derivative is assumed.
-- source:
--   Lagrange mean value theorem (Mathlib.Analysis.Calculus.Deriv.MeanValue, exists_deriv_eq_slope); right-derivative approximation for the scale denominator of Kyprianou (2006), Theorem 8.10(i), pp. 227–228.

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic

open Filter Set
open scoped Topology

namespace Kyprianou.Ch08.StageB
/-- Realise a right derivative as a limit of ordinary derivatives at nearby
interior points without any continuity assumption on the ordinary derivative.
The selected right thresholds need not be monotone. -/
theorem exists_rightThresholds_deriv_tendsto
    {f : ℝ → ℝ} {a d : ℝ}
    (hcont : ContinuousOn f (Ici a)) (hdiff : DifferentiableOn ℝ f (Ioi a))
    (hd : HasDerivWithinAt f d (Ici a) a) :
    ∃ u : ℕ → ℝ,
      (∀ n, a < u n ∧ u n < a + 1 / ((n : ℝ) + 1)) ∧
      Tendsto u atTop (𝓝 a) ∧ Tendsto (fun n => deriv f (u n)) atTop (𝓝 d) := by sorry
end Kyprianou.Ch08.StageB

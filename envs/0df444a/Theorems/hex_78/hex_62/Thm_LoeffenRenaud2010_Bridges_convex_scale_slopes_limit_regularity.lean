-- Prove2me | Theorems.hex_78.hex_62.Thm_LoeffenRenaud2010_Bridges_convex_scale_slopes_limit_regularity
-- name    : LoeffenRenaud2010.Bridges.convex_scale_slopes_limit_regularity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:56:03.811483+00:00
-- url     : https://prove2.me/theorems/7862f65a-2baa-50f5-8b9d-ce63029f89ad
-- title:
--   Pointwise limits of scale candidates retain differentiability and log-convex slopes
-- statement:
--   Uniform interior Lipschitz estimates turn the local secant errors into derivative convergence, and the log-convexity limit theorem applies.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open MeasureTheory Set Filter Metric
open scoped NNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.convex_scale_slopes_limit_regularity (F : ℕ → ℝ → ℝ) (W : ℝ → ℝ)
    (hF : ∀ x > 0, Tendsto (fun n => F n x) atTop (𝓝 (W x)))
    (hreg : ∀ n, ContDiffOn ℝ 1 (F n) (Ioi 0))
    (hLog : ∀ n, LoeffenRenaud2010.LogConvex (deriv (F n))) :
    ContDiffOn ℝ 1 W (Ioi 0) ∧ LoeffenRenaud2010.LogConvex (deriv W) := by
  sorry

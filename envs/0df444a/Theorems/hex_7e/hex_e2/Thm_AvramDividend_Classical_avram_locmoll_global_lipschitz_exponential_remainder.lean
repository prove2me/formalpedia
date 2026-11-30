-- Prove2me | Theorems.hex_7e.hex_e2.Thm_AvramDividend_Classical_avram_locmoll_global_lipschitz_exponential_remainder
-- name    : AvramDividend.Classical.avram_locmoll_global_lipschitz_exponential_remainder
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:43:07.115121+00:00
-- url     : https://prove2.me/theorems/7ee22231-8944-55b4-9027-c55e560b7ec3
-- title:
--   Exponential-coordinate remainder of globally Lipschitz smooth functions with a linear-growth envelope
-- statement:
--   For any globally Lipschitz twice continuously differentiable function, its exponential-coordinate Taylor remainder is continuous on the positive half-line, dominated by a continuous envelope bounded away from zero. The envelope is the sum of the quadratic exponential weight and the exponential deficit from the linear increment.
-- source:
--   Supporting lemma for 236ff61f-7bbe-42c7-a6d3-5936810eac48; extends 404387e9 and a0060cf1.

import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Exponential
open Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_global_lipschitz_exponential_remainder
    (w : ℝ → ℝ) (hw : ContDiff ℝ 2 w)
    (L : ℝ) (hL : 0 ≤ L) (hLip : ∀ u v : ℝ, |w u - w v| ≤ L * |u - v|)
    (x : ℝ) :
    ∃ (H G : ℝ → ℝ) (K : ℝ),
      0 ≤ K ∧ ContinuousOn H (Ioi 0) ∧ ContinuousOn G (Ioi 0) ∧
      (∀ u > 0, |H u| ≤ G u) ∧
      (∀ a > 0, ∃ M : ℝ, ∀ u ≥ a, G u ≤ M) ∧
      H 1 = (iteratedDeriv 2 w x - deriv w x)/2 ∧ G 1 = K*(3/2) ∧
      (∀ z : ℝ, w (x+z) = w x + deriv w x*(Real.exp z-1) +
        (Real.exp z-1)^2*H (Real.exp z)) ∧
      (∀ z : ℝ, (Real.exp z-1)^2*G (Real.exp z) =
        K*((Real.exp z-1)^2 + (Real.exp z-1-z))) := by sorry

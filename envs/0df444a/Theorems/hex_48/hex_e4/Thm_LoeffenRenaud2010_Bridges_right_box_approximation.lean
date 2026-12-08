-- Prove2me | Theorems.hex_48.hex_e4.Thm_LoeffenRenaud2010_Bridges_right_box_approximation
-- name    : LoeffenRenaud2010.Bridges.right_box_approximation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T14:18:27.880054+00:00
-- url     : https://prove2.me/theorems/48e4f860-830e-555f-b5b4-0d077c9f3353
-- title:
--   The right box average is smooth on active reserves and lies below the right endpoint
-- statement:
--   The endpoint difference is continuously differentiable on the positive band. Averages are bounded by the right endpoint of a monotone candidate.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter
open scoped Interval Topology ContDiff
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.right_box_approximation (v : ℝ → ℝ) (hI : ∀ a b, IntervalIntegrable v volume a b)
    (hC : ContDiffOn ℝ 1 v (Ioi 0)) (hM : Monotone v)
    (e : ℝ) (he : 0 < e) :
    let B := fun x => (∫ t in (x+e)..(x+2*e), v t)/e
    (∀ x > -e, HasDerivAt B ((v (x+2*e)-v (x+e))/e) x) →
    Continuous B ∧ ContDiffOn ℝ 2 B (Ioi (-e)) ∧ ∀ x, B x ≤ v (x+2*e) := by
  sorry

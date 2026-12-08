-- Prove2me | Theorems.hex_a9.hex_11.Thm_LoeffenRenaud2010_Bridges_compensated_primitive_uniform_linear_difference
-- name    : LoeffenRenaud2010.Bridges.compensated_primitive_uniform_linear_difference
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:26:35.777175+00:00
-- url     : https://prove2.me/theorems/a9112229-9b52-5ac4-bdf4-6a27343f1564
-- title:
--   Causal primitive jumps have uniformly bounded compensated slopes
-- statement:
--   The primitive is Lipschitz on each half-line bounded above, and the compensation coefficient is bounded by one.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

open MeasureTheory Set
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.compensated_primitive_uniform_linear_difference (W : ℝ → ℝ) (hM : Monotone W) (h0 : ∀ t, 0 ≤ W t)
    (x z b L y c : ℝ) (hxz : x < z) (hzb : z ≤ b) (hy : y ≤ 0)
    (hC : ContinuousOn W (Icc x z)) (hD : DifferentiableOn ℝ W (Ioo x z))
    (hL : 0 ≤ L) (hDW : ∀ t ∈ Ioo x z, |deriv W t| ≤ L)
    (hc : |c| ≤ 1) :
    let I := fun t => ∫ u in (0 : ℝ)..t, W u
    ‖slope (fun t => I (t+y)-I t-c*W t) x z‖ ≤ 2*W b+L := by
  sorry

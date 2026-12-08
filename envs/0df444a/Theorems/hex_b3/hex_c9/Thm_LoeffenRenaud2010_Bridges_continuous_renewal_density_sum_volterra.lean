-- Prove2me | Theorems.hex_b3.hex_c9.Thm_LoeffenRenaud2010_Bridges_continuous_renewal_density_sum_volterra
-- name    : LoeffenRenaud2010.Bridges.continuous_renewal_density_sum_volterra
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T07:30:09.146982+00:00
-- url     : https://prove2.me/theorems/b3c90539-ff91-52a9-913b-9a8621584833
-- title:
--   Summing the factorially bounded convolution series solves the Volterra renewal equation
-- statement:
--   Use the uniform Weierstrass bound on every compact interval, then interchange the summation with the convolution integral. The resulting density is continuous, dominates the original nonnegative kernel and solves the actual Volterra equation.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.continuous_renewal_density_sum_volterra (f : ℝ → ℝ) (F : ℕ → ℝ → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hf : ContinuousOn f (Ici 0))
    (hfB : ∀ x ≥ (0 : ℝ), 0 ≤ f x ∧ f x ≤ M)
    (hF : ∀ n, ContinuousOn (F n) (Ici 0) ∧
      ∀ x ≥ (0 : ℝ), 0 ≤ F n x ∧ F n x ≤ M * M^n * x^n / (n.factorial : ℝ))
    (h0 : ∀ x ≥ (0 : ℝ), F 0 x = f x)
    (hstep : ∀ (n : ℕ) (x : ℝ), 0 ≤ x →
      F (n+1) x = ∫ y in (0 : ℝ)..x, F n (x-y) * f y) :
    ContinuousOn (fun x => ∑' n, F n x) (Ici 0) ∧
      (∀ x ≥ (0 : ℝ), Summable (fun n => F n x) ∧
        f x ≤ ∑' n, F n x) ∧
      (∀ x ≥ (0 : ℝ), (∑' n, F n x) = f x + ∫ y in (0 : ℝ)..x, (∑' n, F n (x-y)) * f y) := by
  sorry

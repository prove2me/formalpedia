-- Prove2me | Theorems.hex_c2.hex_ec.Thm_LoeffenRenaud2010_Bridges_scale_derivative_from_renewal_series
-- name    : LoeffenRenaud2010.Bridges.scale_derivative_from_renewal_series
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T08:27:32.525402+00:00
-- url     : https://prove2.me/theorems/c2ecfb60-9623-57f7-a36e-fad7bbd2ce8a
-- title:
--   A scale function represented by a bounded log-convex renewal kernel has log-convex derivative
-- statement:
--   Apply the continuous renewal theorem and differentiate the integrated renewal density on the positive half-line.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Theorems.hex_6c.hex_83.Thm_LoeffenRenaud2010_lemma22
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.scale_derivative_from_renewal_series (f W : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hmeas : Measurable (fun x : ℝ => if 0 < x then f x else 0))
    (hLC : LoeffenRenaud2010.LogConvex f)
    (hbound : ∃ M : ℝ, ∀ x > (0 : ℝ), f x ≤ M)
    (hLaplace : ∃ l₀ : ℝ, ∀ l > l₀,
       IntegrableOn (fun x => Real.exp (-l*x) * f x) (Ioi 0))
    (hseries : ∀ x ≥ (0 : ℝ), c * W x = ∑' n : ℕ, LoeffenRenaud2010.renewalPower f n x) :
    ContDiffOn ℝ 1 W (Ioi 0) ∧ LoeffenRenaud2010.LogConvex (deriv W) := by
  sorry

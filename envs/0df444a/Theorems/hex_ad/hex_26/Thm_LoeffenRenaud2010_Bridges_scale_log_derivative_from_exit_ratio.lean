-- Prove2me | Theorems.hex_ad.hex_26.Thm_LoeffenRenaud2010_Bridges_scale_log_derivative_from_exit_ratio
-- name    : LoeffenRenaud2010.Bridges.scale_log_derivative_from_exit_ratio
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T10:58:10.402515+00:00
-- url     : https://prove2.me/theorems/ad26784b-ddae-586f-8c39-cac375bb1a17
-- title:
--   The log derivative tends to the one-sided exponential rate
-- statement:
--   Combine fixed-width exit convergence with log concavity and a unit-interval secant squeeze.
-- source:
--   Loeffen and Renaud (2010), support for Lemma 2.2.

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Deriv

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.scale_log_derivative_from_exit_ratio (W : ℝ → ℝ) (φ : ℝ)
    (hpos : ∀ x : ℝ, 0 < x → 0 < W x)
    (hdiff : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ W x)
    (hconc : ConcaveOn ℝ (Ioi 0) (fun x => Real.log (W x)))
    (hR : Tendsto (fun x : ℝ => W x / W (x+1)) atTop (𝓝 (Real.exp (-φ)))) :
    Tendsto (fun x : ℝ => deriv W x / W x) atTop (𝓝 φ) := by
  sorry

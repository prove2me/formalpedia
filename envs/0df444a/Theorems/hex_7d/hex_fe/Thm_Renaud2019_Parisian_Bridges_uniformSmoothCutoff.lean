-- Prove2me | Theorems.hex_7d.hex_fe.Thm_Renaud2019_Parisian_Bridges_uniformSmoothCutoff
-- name    : Renaud2019.Parisian.Bridges.uniformSmoothCutoff
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:47:59.946836+00:00
-- url     : https://prove2.me/theorems/7dfe79ca-c875-5706-b9c0-491b78723d33
-- title:
--   Compact cutoff with a common derivative bound
-- statement:
--   Smooth bounded tests with derivative of modulus at most one admit compact cutoffs with a common Lipschitz constant depending only on the reserve band. The cutoff agrees on the band enlarged by one and the derivatives agree on the band.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

open Filter Set Metric
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.uniformSmoothCutoff (R : ℝ) (hR : 0 < R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℝ → ℝ), ContDiff ℝ 2 f →
      (∀ y, 0 ≤ f y ∧ f y ≤ 1) → (∀ y, |deriv f y| ≤ 1) →
      ∃ w : ℝ → ℝ,
        ContDiff ℝ 2 w ∧ (∀ y, 0 ≤ w y ∧ w y ≤ 1) ∧
        (∀ u v, |w u-w v| ≤ K*|u-v|) ∧
        (∀ y ≤ -(R+2), w y = 0) ∧ (∀ y ≥ R+2, w y = 0) ∧
        (∀ y, |y| ≤ R+1 → w y = f y) ∧
        (∀ y, |y| ≤ R → deriv w y = deriv f y) := by sorry

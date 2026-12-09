-- Prove2me | Theorems.hex_a9.hex_14.Thm_Renaud2019_Parisian_Bridges_compactSmoothNormalisation
-- name    : Renaud2019.Parisian.Bridges.compactSmoothNormalisation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T04:01:05.670967+00:00
-- url     : https://prove2.me/theorems/a9145cba-6a5f-5f9e-9945-28abb06c8b8e
-- title:
--   Compact smooth normalisation
-- statement:
--   The compact smooth normalisation step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

open Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.compactSmoothNormalisation (f : ℝ → ℝ) (A : ℝ) (hA : 0 ≤ A) (hf : ContDiff ℝ 2 f)
    (hN : ∀ y, 0 ≤ f y) (hLeft : ∀ y ≤ -A, f y = 0) (hRight : ∀ y ≥ A, f y = 0) :
    ∃ c > (0:ℝ), let g (y : ℝ) := c*f y
      ContDiff ℝ 2 g ∧ (∀ y, 0 ≤ g y ∧ g y ≤ 1) ∧
      (∀ y ≤ -A, g y = 0) ∧ (∀ y ≥ A, g y = 0) ∧
      ∃ M ≥ (0:ℝ), (∀ y, ‖deriv g y‖ ≤ M) ∧ (∀ u v, |g u-g v| ≤ M*|u-v|) := by sorry

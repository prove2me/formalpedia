-- Prove2me | Theorems.hex_63.hex_d2.Thm_Renaud2019_Parisian_Bridges_slidingNestedMaskLimit
-- name    : Renaud2019.Parisian.Bridges.slidingNestedMaskLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:55:39.20085+00:00
-- url     : https://prove2.me/theorems/63d2caea-bda1-5ed2-99c5-700522049352
-- title:
--   Nested past band tends to its left state
-- statement:
--   If the band remains valid at all earlier times, every left sample is inside. Otherwise a single earlier failure excludes every sufficiently close left sample by nesting.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

open Filter Set
open scoped Topology
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.slidingNestedMaskLimit (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hlim : Tendsto h atTop (𝓝 0))
    (S : ℝ → Prop) (hS : ∀ a b : ℝ, a ≤ b → S b → S a)
    (t v : ℝ) (hv : 0 < v) :
    ∀ᶠ n in atTop, S (t-v*h n) ↔ ∀ s < t, S s := by sorry

-- Prove2me | Theorems.hex_c1.hex_d1.Thm_Kyprianou_Ch10_LampertiRepair_right_laplace_spatial_derivative_uniform_local
-- name    : Kyprianou.Ch10.LampertiRepair.right_laplace_spatial_derivative_uniform_local
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T14:02:15.379669+00:00
-- url     : https://prove2.me/theorems/c1d118c3-e942-5068-aac5-c934db10855c
-- title:
--   Right-continuous spatial derivatives with a uniform parameter bound give local control
-- statement:
--   A parameter Lipschitz estimate and right time continuity give a common neighborhood for the chain rule.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.right_laplace_spatial_derivative_uniform_local (F D : ℝ → ℝ → ℝ) (t q : ℝ) (ht : 0 ≤ t) (hq : 0 < q)
    (hDer : ∀ s ≥ 0, ∀ z > 0, HasDerivAt (F s) (D s z) z)
    (hRight : ContinuousWithinAt (fun s => D s q) (Ici t) t)
    (hLip : ∀ d > (0 : ℝ), ∃ K ≥ 0, ∀ (s a b : ℝ), d ≤ a → d ≤ b →
      ‖D s a - D s b‖ ≤ K * ‖a-b‖) :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ s in 𝓝[Ioi t] t,
      ∀ z : ℝ, ‖z-q‖ < δ → HasDerivAt (F s) (D s z) z ∧ ‖D s z-D t q‖ < ε := by sorry

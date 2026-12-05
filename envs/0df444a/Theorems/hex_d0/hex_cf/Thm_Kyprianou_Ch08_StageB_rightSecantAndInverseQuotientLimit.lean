-- Prove2me | Theorems.hex_d0.hex_cf.Thm_Kyprianou_Ch08_StageB_rightSecantAndInverseQuotientLimit
-- name    : Kyprianou.Ch08.StageB.rightSecantAndInverseQuotientLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:29:10.182234+00:00
-- url     : https://prove2.me/theorems/d0cfe0d4-3191-582b-9a0d-d50d5cdb4f01
-- title:
--   Finite critical right secant and matching inverse quotient
-- statement:
--   A convex real function with the stated nonnegative right root parametrization has a finite right slope at each nonnegative root level, and the inverse-level quotient has the same limit.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Set
open scoped Topology
set_option autoImplicit false

/-- For a convex function with a largest-root parametrization, the
right secants at the largest root and the inverse quotients in the
level parameter converge to the same finite limit. -/

theorem Kyprianou.Ch08.StageB.rightSecantAndInverseQuotientLimit (f φ : ℝ → ℝ)
    (hConv : ConvexOn ℝ (Ici (0 : ℝ)) f)
    (hRoot : ∀ q : ℝ, 0 ≤ q → 0 ≤ φ q ∧ f (φ q) = q)
    (hDom : ∀ q : ℝ, 0 ≤ q → ∀ x : ℝ, 0 ≤ x → (φ q < x ↔ q < f x))
    (p : ℝ) (hp : 0 ≤ p) :
    ∃ L : ℝ,
      Tendsto (fun h : ℝ => (f (φ p + h) - f (φ p)) / h) (𝓝[>] 0) (𝓝 L) ∧
      Tendsto (fun h : ℝ => h / (φ (h + p) - φ p)) (𝓝[>] 0) (𝓝 L) := by sorry

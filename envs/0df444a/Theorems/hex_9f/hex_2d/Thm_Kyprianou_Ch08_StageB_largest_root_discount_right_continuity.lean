-- Prove2me | Theorems.hex_9f.hex_2d.Thm_Kyprianou_Ch08_StageB_largest_root_discount_right_continuity
-- name    : Kyprianou.Ch08.StageB.largest_root_discount_right_continuity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:53:25.98142+00:00
-- url     : https://prove2.me/theorems/9f2d6297-2c62-5f25-9d8b-cfaa25a24fb4
-- title:
--   Right continuity of the largest Laplace root
-- statement:
--   The selected nonnegative largest root is right-continuous in the discount at every nonnegative base.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Filter Set Topology

/-- The largest selected right root is right-continuous in its discount parameter. -/

theorem Kyprianou.Ch08.StageB.largest_root_discount_right_continuity (ψ φ : ℝ → ℝ)
    (hR : ∀ q : ℝ, 0 ≤ q → 0 ≤ φ q ∧ ψ (φ q) = q)
    (hD : ∀ q : ℝ, 0 ≤ q → ∀ β : ℝ, 0 ≤ β → (φ q < β ↔ q < ψ β))
    (p : ℝ) (hp : 0 ≤ p) :
    Tendsto (fun h : ℝ => φ (h+p)) (𝓝[>] (0 : ℝ)) (𝓝 (φ p)) := by sorry

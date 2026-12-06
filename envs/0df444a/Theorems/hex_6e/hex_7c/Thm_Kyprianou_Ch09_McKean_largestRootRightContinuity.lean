-- Prove2me | Theorems.hex_6e.hex_7c.Thm_Kyprianou_Ch09_McKean_largestRootRightContinuity
-- name    : Kyprianou.Ch09.McKean.largestRootRightContinuity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T03:34:24.537545+00:00
-- url     : https://prove2.me/theorems/6e7c0d6e-e258-5c59-9304-49a435404213
-- title:
--   Right continuity of the positive Laplace root
-- statement:
--   Trap the nearby root between the base root and any strictly larger test point on the increasing branch.
-- source:
--   Kyprianou (2006), Chapter 9.

import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

open Set Filter
open scoped Topology
set_option autoImplicit false

/-- If each positive-rate largest root separates the positive transform
domain, then it approaches a base root continuously from above on the
right. This applies at a positive critical Esscher rate and at q=0. -/

theorem Kyprianou.Ch09.McKean.largestRootRightContinuity (ψ Φ : ℝ → ℝ) (c : ℝ) (hc : 0 ≤ c) (hq : 0 ≤ ψ c)
    (hAbove : ∀ b : ℝ, c < b → ψ c < ψ b)
    (hRoot : ∀ q : ℝ, 0 < q → ψ (Φ q) = q)
    (hCut : ∀ q b : ℝ, 0 < q → 0 ≤ b → (Φ q < b ↔ q < ψ b)) :
    Tendsto (fun h : ℝ => Φ (h+ψ c)) (𝓝[>] 0) (𝓝 c) ∧
      ∀ h : ℝ, 0 < h → c < Φ (h+ψ c) ∧ ψ (Φ (h+ψ c)) = h+ψ c := by sorry

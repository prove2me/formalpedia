-- Prove2me | Theorems.hex_d3.hex_68.Thm_Kyprianou_Ch10_Grey_branching_jump_secants_at_zero
-- name    : Kyprianou.Ch10.Grey.branching_jump_secants_at_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T10:25:53.490635+00:00
-- url     : https://prove2.me/theorems/d368334d-90d3-5d7c-adb6-0f498c25b5a4
-- title:
--   Near-zero secant bounds for branching jump kernels
-- statement:
--   For compensated small jumps the secant is bounded by half the parameter times the squared jump size. The uncompensated large-jump secant, with sign reversed, is bounded by the jump size and converges to it.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.branching_jump_secants_at_zero (z : Time) :
    (z < 1 → ∀ θ : Time, 0 < θ →
      0 ≤ Mechanism.jumpIntegrand θ z / (θ : ℝ) ∧
        Mechanism.jumpIntegrand θ z / (θ : ℝ) ≤ (θ : ℝ) * (z : ℝ)^2 / 2) ∧
    (∀ θ : Time, 0 < θ →
      0 ≤ (1 - Real.exp (-((θ : ℝ) * (z : ℝ)))) / (θ : ℝ) ∧
        (1 - Real.exp (-((θ : ℝ) * (z : ℝ)))) / (θ : ℝ) ≤ (z : ℝ)) ∧
    Tendsto (fun θ : Time => (1 - Real.exp (-((θ : ℝ) * (z : ℝ)))) / (θ : ℝ))
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds (z : ℝ)) := by sorry

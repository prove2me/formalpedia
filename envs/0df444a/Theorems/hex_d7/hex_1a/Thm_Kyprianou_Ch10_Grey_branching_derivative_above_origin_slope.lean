-- Prove2me | Theorems.hex_d7.hex_1a.Thm_Kyprianou_Ch10_Grey_branching_derivative_above_origin_slope
-- name    : Kyprianou.Ch10.Grey.branching_derivative_above_origin_slope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T12:54:48.071624+00:00
-- url     : https://prove2.me/theorems/d71a8b26-f3d3-5c86-83c0-3be26480b2f7
-- title:
--   The branching derivative lies above its origin slope
-- statement:
--   Convexity bounds each secant from zero below the derivative at its right endpoint. The right slope gives the limiting lower bound for all such secants.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Instances.EReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.branching_derivative_above_origin_slope (T : Mechanism.Parameters) (hk : T.killing = 0)
    (hM : FiniteLargeJumpFirstMoment T) (ρ : ℝ)
    (hρ : HasRightSlope (Mechanism.psi T) (ρ : EReal))
    (r : ℝ) (hr : 0 < r) :
    ρ ≤ deriv (fun v : ℝ => Mechanism.psi T v.toNNReal) r := by sorry

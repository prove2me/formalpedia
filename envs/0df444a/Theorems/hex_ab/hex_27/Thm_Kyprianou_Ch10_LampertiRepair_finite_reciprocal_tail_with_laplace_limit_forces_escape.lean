-- Prove2me | Theorems.hex_ab.hex_27.Thm_Kyprianou_Ch10_LampertiRepair_finite_reciprocal_tail_with_laplace_limit_forces_escape
-- name    : Kyprianou.Ch10.LampertiRepair.finite_reciprocal_tail_with_laplace_limit_forces_escape
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T12:45:24.884242+00:00
-- url     : https://prove2.me/theorems/ab270184-1603-548e-b644-ccf4f6bcd230
-- title:
--   Finite reciprocal occupation and an exponential limit force the height to infinity
-- statement:
--   A positive exponential limit would bound the original height and make its reciprocal occupation infinite.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10

theorem Kyprianou.Ch10.LampertiRepair.finite_reciprocal_tail_with_laplace_limit_forces_escape (f : ℝ → ℝ) (q : ℝ) (hq : 0 < q) (L : ℝ)
    (hL : Tendsto (fun t => Real.exp (-(q * f t))) atTop (𝓝 L))
    (hFin : (∫⁻ t in Ioi (0 : ℝ), Clock.positiveReciprocal (f t)) < ⊤) :
    Tendsto f atTop atTop := by sorry

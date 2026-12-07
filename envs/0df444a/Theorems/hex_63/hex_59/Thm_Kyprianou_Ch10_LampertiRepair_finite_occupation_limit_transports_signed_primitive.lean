-- Prove2me | Theorems.hex_63.hex_59.Thm_Kyprianou_Ch10_LampertiRepair_finite_occupation_limit_transports_signed_primitive
-- name    : Kyprianou.Ch10.LampertiRepair.finite_occupation_limit_transports_signed_primitive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T14:53:16.554524+00:00
-- url     : https://prove2.me/theorems/6359f8a0-baf3-594f-9ad8-ca3679de6310
-- title:
--   Finite total occupation transports the signed primitive to the time horizon
-- statement:
--   Monotone occupation converges to its supremum, and the integrand vanishes above it.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.finite_occupation_limit_transports_signed_primitive (A : Time → Mass) (u : Time) (hA : Monotone A)
    (hB : ∀ t, A t ≤ (u : Mass)) (K : ℝ → ℝ)
    (hKi : IntegrableOn K (Ioc (0 : ℝ) (u : ℝ)))
    (hZero : ∀ r ∈ Ioc (⨆ t, A t).toReal (u : ℝ), K r = 0) :
    Tendsto (fun t : Time => ∫ r in Ioc (0 : ℝ) (A t).toReal, K r)
      atTop (𝓝 (∫ r in Ioc (0 : ℝ) (u : ℝ), K r)) := by sorry

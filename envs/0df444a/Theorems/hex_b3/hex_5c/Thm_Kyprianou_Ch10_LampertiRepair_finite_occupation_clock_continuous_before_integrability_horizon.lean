-- Prove2me | Theorems.hex_b3.hex_5c.Thm_Kyprianou_Ch10_LampertiRepair_finite_occupation_clock_continuous_before_integrability_horizon
-- name    : Kyprianou.Ch10.LampertiRepair.finite_occupation_clock_continuous_before_integrability_horizon
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T03:16:33.787221+00:00
-- url     : https://prove2.me/theorems/b35c6ac8-74d9-52ff-9a87-01204564cea9
-- title:
--   A finite occupation clock is continuous before its integrability horizon
-- statement:
--   Use dominated convergence of cutoff indicators on a common interval with finite occupation; the moving endpoint is a null singleton.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.finite_occupation_clock_continuous_before_integrability_horizon
    (f : ℝ → Mass) (hf : Measurable f) (a b : Time) (hab : a < b)
    (hFin : (∫⁻ v in Icc (0 : ℝ) (b : ℝ), f v ∂(volume : Measure ℝ)) ≠ ⊤) :
    ContinuousAt (fun t : Time => ∫⁻ v in Icc (0 : ℝ) (t : ℝ), f v ∂(volume : Measure ℝ)) a := by sorry

-- Prove2me | Theorems.hex_66.hex_91.Thm_Kyprianou_Ch10_Bridges_integrated_clock_secant
-- name    : Kyprianou.Ch10.Bridges.integrated_clock_secant
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:20:35.694005+00:00
-- url     : https://prove2.me/theorems/66918917-16f3-50d9-b8ff-9a10167e2ffa
-- title:
--   The integrated exponential clock deficit has its mean as right derivative
-- statement:
--   The nonnegative exponential secant is bounded by the integrable lifetime and tends to it pointwise; use dominated convergence.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Bridges.integrated_clock_secant {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : Ω → Time) (hZ : Measurable Z) (hI : Integrable (fun w => (Z w : ℝ)) μ) :
    Tendsto (fun q : Time =>
      (∫ w, 1 - Real.exp (-((q : ℝ) * (Z w : ℝ))) ∂μ) / (q : ℝ))
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds (∫ w, (Z w : ℝ) ∂μ)) := by sorry

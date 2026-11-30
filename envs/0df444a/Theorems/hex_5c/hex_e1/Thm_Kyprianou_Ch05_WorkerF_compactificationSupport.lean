-- Prove2me | Theorems.hex_5c.hex_e1.Thm_Kyprianou_Ch05_WorkerF_compactificationSupport
-- name    : Kyprianou.Ch05.WorkerF.compactificationSupport
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:27:34.934499+00:00
-- url     : https://prove2.me/theorems/5ce111a2-575c-42ee-b6ee-0d2852261ac0
-- title:
--   compactificationSupport
-- statement:
--   The exponential image of a nonnegative measure is supported on the unit interval.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.compactificationSupport
    (μ : Measure ℝ) (hs : μ (Iio 0) = 0) :
    Measure.map (fun v : ℝ => Real.exp (-v)) μ (Icc 0 1)ᶜ = 0  := by
  sorry

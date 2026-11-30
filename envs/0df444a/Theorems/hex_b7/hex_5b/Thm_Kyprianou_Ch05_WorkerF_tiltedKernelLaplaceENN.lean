-- Prove2me | Theorems.hex_b7.hex_5b.Thm_Kyprianou_Ch05_WorkerF_tiltedKernelLaplaceENN
-- name    : Kyprianou.Ch05.WorkerF.tiltedKernelLaplaceENN
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:41:08.9729+00:00
-- url     : https://prove2.me/theorems/b75b2bb1-6554-5396-ae33-d4cf322521cc
-- title:
--   tiltedKernelLaplaceENN
-- statement:
--   Exponential tilting and the shifted complement layer-cake identity evaluate the positive jump-kernel Laplace transform.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Theorems.hex_18.hex_7d.Thm_Kyprianou_Ch05_WorkerF_shiftedExpComplementENN
import Theorems.hex_e7.hex_5d.Thm_Kyprianou_Ch05_WorkerF_kernelWeightPointwise
import Theorems.hex_c2.hex_11.Thm_Kyprianou_Ch05_WorkerF_tiltedComplementPointwise
import Mathlib.MeasureTheory.Measure.WithDensity
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.tiltedKernelLaplaceENN
    (Pi : Measure ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    (∫⁻ v in Ioi (0 : ℝ),
      ENNReal.ofReal (a * Real.exp (-a*v)) *
        (∫⁻ z in Ioi v, ENNReal.ofReal (Real.exp (a*z)) ∂Pi) *
        ENNReal.ofReal (Real.exp (-b*v))) =
    ENNReal.ofReal (a/(a+b)) *
      (∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (a*z)-Real.exp (-b*z)) ∂Pi) := by
  sorry

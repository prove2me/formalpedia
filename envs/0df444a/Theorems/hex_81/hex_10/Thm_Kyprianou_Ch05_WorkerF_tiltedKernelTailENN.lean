-- Prove2me | Theorems.hex_81.hex_10.Thm_Kyprianou_Ch05_WorkerF_tiltedKernelTailENN
-- name    : Kyprianou.Ch05.WorkerF.tiltedKernelTailENN
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:44:27.852289+00:00
-- url     : https://prove2.me/theorems/8110e943-4370-4132-a799-2459c20c6c92
-- title:
--   tiltedKernelTailENN
-- statement:
--   Translate the positive tail by its threshold and apply the tilted layer-cake identity to evaluate its mass exactly.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Theorems.hex_18.hex_7d.Thm_Kyprianou_Ch05_WorkerF_shiftedExpComplementENN
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.WithDensity
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.tiltedKernelTailENN
    (Pi : Measure ℝ) (a u : ℝ) (ha : 0 < a) :
    (∫⁻ v in Ioi u, ENNReal.ofReal (a * Real.exp (-a*v)) *
        (∫⁻ z in Ioi v, ENNReal.ofReal (Real.exp (a*z)) ∂Pi)) =
      ENNReal.ofReal (Real.exp (-a*u)) *
        (∫⁻ z in Ioi u, ENNReal.ofReal (Real.exp (a*z)-Real.exp (a*u)) ∂Pi) := by
  sorry

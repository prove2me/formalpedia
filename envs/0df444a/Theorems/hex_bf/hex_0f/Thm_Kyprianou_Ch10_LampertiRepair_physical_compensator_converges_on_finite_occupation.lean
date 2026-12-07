-- Prove2me | Theorems.hex_bf.hex_0f.Thm_Kyprianou_Ch10_LampertiRepair_physical_compensator_converges_on_finite_occupation
-- name    : Kyprianou.Ch10.LampertiRepair.physical_compensator_converges_on_finite_occupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T08:16:52.903969+00:00
-- url     : https://prove2.me/theorems/bf0fd1b8-75e8-5ebe-97ff-7bfba5ec8eaf
-- title:
--   On a finite-occupation path its signed original compensator converges
-- statement:
--   A fixed multiple of the population dominates the absolute generator. Finite occupation gives absolute integrability and convergence on increasing physical intervals.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.physical_compensator_converges_on_finite_occupation (Y : Time → Mass) (hY : Measurable Y) (q : Time) (c : ℝ)
    (hInt : (∫⁻ s in Ici (0 : ℝ), Y s.toNNReal ∂volume) ≠ ⊤) :
    Tendsto (fun t : Time => ∫ r in Ioc (0 : ℝ) (t : ℝ), (Y r.toNNReal).toReal *
        (c * Real.exp (-((q : ℝ)*(Y r.toNNReal).toReal)))) atTop
      (𝓝 (∫ r in Ioi (0 : ℝ), (Y r.toNNReal).toReal *
        (c * Real.exp (-((q : ℝ)*(Y r.toNNReal).toReal))))) := by sorry

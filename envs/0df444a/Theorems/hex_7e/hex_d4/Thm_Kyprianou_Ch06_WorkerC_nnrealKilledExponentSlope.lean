-- Prove2me | Theorems.hex_7e.hex_d4.Thm_Kyprianou_Ch06_WorkerC_nnrealKilledExponentSlope
-- name    : Kyprianou.Ch06.WorkerC.nnrealKilledExponentSlope
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T22:38:15.755517+00:00
-- url     : https://prove2.me/theorems/7ed417dd-7852-5464-b644-55080e2c753e
-- title:
--   Dominated large-argument Laplace slope for the actual nonnegative ladder-time jump measure
-- statement:
--   Dominated large-argument Laplace slope for the actual nonnegative ladder-time jump measure
-- source:
--   Kyprianou (2006), Chapter 6, Theorems 6.7–6.10 and Corollary 6.11

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
open MeasureTheory Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.nnrealKilledExponentSlope
    (kill d : NNReal) (nu : Measure NNReal)
    (hInt : (∫⁻ y : NNReal, ENNReal.ofReal (min 1 (y : Real)) ∂nu) < ⊤) :
    Tendsto (fun q : Real => ((kill : Real) + (d : Real) * q +
      (∫⁻ y : NNReal, ENNReal.ofReal
        (1 - Real.exp (-q * (y : Real))) ∂nu).toReal) / q)
      atTop (nhds (d : Real)) := by
  sorry

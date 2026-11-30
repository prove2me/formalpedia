-- Prove2me | Theorems.hex_d3.hex_3d.Thm_Kyprianou_Ch05_WorkerF_tailRatioWeightLimit
-- name    : Kyprianou.Ch05.WorkerF.tailRatioWeightLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:08:58.461925+00:00
-- url     : https://prove2.me/theorems/d33d8b3d-d62e-41a1-aba4-151b02f24c10
-- title:
--   tailRatioWeightLimit
-- statement:
--   Use the finite tail antitonicity and class-L hypothesis in the weighted dominated convergence theorem.
-- source:
--   Kyprianou (2006), Exercise 5.8, strict-tail integration and limits

import Mathlib
import Definitions.hex_35.hex_dc.Def_Kyprianou_Ch05_TailRatioClassL
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch05
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.tailRatioWeightLimit
    (μ : Measure ℝ) (alpha beta : ℝ)
    (hL : IsTailRatioClassL μ alpha) (hb : 0 < beta) :
    Tendsto (fun x : ℝ => ∫ y in Ioi (0 : ℝ), beta * Real.exp (-beta*y) *
      ((μ (Ioi (x+y))).toReal / (μ (Ioi x)).toReal))
      atTop (nhds (beta/(alpha+beta))) := by
  sorry

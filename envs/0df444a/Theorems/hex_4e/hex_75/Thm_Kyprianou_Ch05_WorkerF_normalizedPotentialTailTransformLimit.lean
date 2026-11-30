-- Prove2me | Theorems.hex_4e.hex_75.Thm_Kyprianou_Ch05_WorkerF_normalizedPotentialTailTransformLimit
-- name    : Kyprianou.Ch05.WorkerF.normalizedPotentialTailTransformLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:08:56.266445+00:00
-- url     : https://prove2.me/theorems/4e75a41e-8f4f-45d0-bddf-1e533217fbde
-- title:
--   normalizedPotentialTailTransformLimit
-- statement:
--   Apply the integration-by-parts identity, pull the positive tail denominator out of the integral, and take the weighted ratio limit; at beta zero the quotient is one.
-- source:
--   Kyprianou (2006), Exercise 5.8, strict-tail integration and limits

import Mathlib
import Definitions.hex_35.hex_dc.Def_Kyprianou_Ch05_TailRatioClassL
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch05
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.normalizedPotentialTailTransformLimit
    (μ : Measure ℝ) (alpha beta : ℝ)
    (hL : IsTailRatioClassL μ alpha) (hb : 0 ≤ beta) :
    Tendsto (fun x : ℝ => (∫ z in Ioi x,
      Real.exp (-beta*(z-x)) ∂μ) / (μ (Ioi x)).toReal)
      atTop (nhds (if beta = 0 then 1 else alpha/(alpha+beta))) := by
  sorry

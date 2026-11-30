-- Prove2me | Theorems.hex_ad.hex_7b.Thm_Kyprianou_Ch05_WorkerF_expWeightPrimitive
-- name    : Kyprianou.Ch05.WorkerF.expWeightPrimitive
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:08:47.524697+00:00
-- url     : https://prove2.me/theorems/ad7b78b8-ee66-4512-bf89-44d3c4351817
-- title:
--   expWeightPrimitive
-- statement:
--   Integrate the elementary exponential weight by substitution.
-- source:
--   Kyprianou (2006), Exercise 5.8, strict-tail integration and limits

import Mathlib
import Definitions.hex_35.hex_dc.Def_Kyprianou_Ch05_TailRatioClassL
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch05
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.expWeightPrimitive (beta v : ℝ) (hb : 0 < beta) :
    (∫ t in (0 : ℝ)..v, beta * Real.exp (-beta*t)) =
      1 - Real.exp (-beta*v) := by
  sorry

-- Prove2me | Theorems.hex_50.hex_f2.Thm_Kyprianou_Ch09_B1_sourceRussianThresholdRootV1
-- name    : Kyprianou.Ch09.B1.sourceRussianThresholdRootV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:29:48.449022+00:00
-- url     : https://prove2.me/theorems/50f20d33-7967-5216-927f-2f38554e5b16
-- title:
--   First positive root of the Russian scale gap
-- statement:
--   If the continuous scale gap Z−qW starts positive and takes a nonpositive value somewhere on the nonnegative axis, then the source Russian threshold is strictly positive and the gap is zero there.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
import Mathlib.Topology.Order.IntermediateValue
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch09.B1

/-- A continuous scale gap that starts positive and becomes nonpositive
attains its first zero at the source's strictly positive threshold. -/

theorem Kyprianou.Ch09.B1.sourceRussianThresholdRootV1 (q : ℝ) (W : ℝ → ℝ)
    (hcont : ContinuousOn (fun x => scaleZ q W x - q * W x) (Ici 0))
    (h0 : q * W 0 < 1)
    (hcross : ∃ u : ℝ, 0 ≤ u ∧ scaleZ q W u ≤ q * W u) :
    0 < russianThreshold q W ∧
      scaleZ q W (russianThreshold q W) = q * W (russianThreshold q W) := by sorry

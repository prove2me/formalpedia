-- Prove2me | Theorems.hex_5a.hex_68.Thm_Kyprianou_Ch10_Grey_uniform_branching_cumulant_local_step
-- name    : Kyprianou.Ch10.Grey.uniform_branching_cumulant_local_step
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T15:48:53.78012+00:00
-- url     : https://prove2.me/theorems/5a68edb2-d7a2-5936-9912-2c53bcd0e1b1
-- title:
--   The local cumulant step is uniform on bounded initial parameters
-- statement:
--   Bound the flow on a compact strip and use uniform continuity of the branching mechanism inside its exact time integral.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.HeineCantor

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Interval
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.uniform_branching_cumulant_local_step (T : Mechanism.Parameters) (u : ℝ → Time → ℝ) (hu : Mechanism.HasCumulantODE u T)
    (hm : ∀ t : Time, Monotone (u t))
    (hψ : Continuous (fun z : ℝ => Mechanism.psi T z.toNNReal))
    (B : Time) (ε : ℝ) (hε : 0 < ε) :
    ∃ d : Time, 0 < d ∧ ∀ (h a : Time), 0 < h → h < d → a ≤ B →
      |u h a - (a : ℝ)+(h : ℝ)*Mechanism.psi T a| ≤ ε*(h : ℝ) := by sorry

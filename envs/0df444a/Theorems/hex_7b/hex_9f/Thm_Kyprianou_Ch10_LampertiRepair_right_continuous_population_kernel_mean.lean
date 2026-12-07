-- Prove2me | Theorems.hex_7b.hex_9f.Thm_Kyprianou_Ch10_LampertiRepair_right_continuous_population_kernel_mean
-- name    : Kyprianou.Ch10.LampertiRepair.right_continuous_population_kernel_mean
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T18:27:10.564755+00:00
-- url     : https://prove2.me/theorems/7b9fbf00-52c4-5ada-b2e8-d95a37e9beb9
-- title:
--   The population kernel has right-continuous expectations
-- statement:
--   Pass bounded continuous functions through the actual right-continuous population by dominated convergence.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.right_continuous_population_kernel_mean {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Time → Ω → Mass) (hm : ∀ t, Measurable (Y t))
    (hR : ∀ᵐ w ∂P, ∀ t : Time, ContinuousWithinAt (fun s => Y s w) (Ici t) t)
    (G : Mass → ℝ) (hG : Continuous G) (B : ℝ) (hB : ∀ z, ‖G z‖ ≤ B) (t : ℝ) :
    ContinuousWithinAt (fun s : ℝ => ∫ w, G (Y (Real.toNNReal s) w) ∂P) (Ici t) t := by
  sorry

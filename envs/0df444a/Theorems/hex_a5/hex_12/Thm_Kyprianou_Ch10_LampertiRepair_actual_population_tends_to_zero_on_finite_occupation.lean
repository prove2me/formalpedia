-- Prove2me | Theorems.hex_a5.hex_12.Thm_Kyprianou_Ch10_LampertiRepair_actual_population_tends_to_zero_on_finite_occupation
-- name    : Kyprianou.Ch10.LampertiRepair.actual_population_tends_to_zero_on_finite_occupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T09:51:00.513065+00:00
-- url     : https://prove2.me/theorems/a512480e-71b1-5db5-bcc4-9f2ffd8b61ee
-- title:
--   Finite total progeny forces the actual population to converge to zero
-- statement:
--   On the original infinite physical horizon, the bounded-occupation exponential martingale and its absolutely integrable signed compensator converge. Finite total occupation forces the resulting Laplace limit to be one.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem Kyprianou.Ch10.LampertiRepair.actual_population_tends_to_zero_on_finite_occupation
    {Ω : Type} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (hY : HasCadlagPaths Y)
    (T : Mechanism.Parameters) (hID : HasIdentifiedMechanism Y T) (x : Time) :
    ∀ᵐ w ∂Y.law x,
      (∫⁻ s in Ici (0 : ℝ), Y.process s.toNNReal w ∂volume) ≠ ⊤ →
      Tendsto (fun t : Time => Y.process t w) atTop (𝓝 0) := by sorry

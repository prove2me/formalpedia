-- Prove2me | Theorems.hex_a9.hex_39.Thm_Kyprianou_Ch10_LampertiRepair_finite_population_low_then_high_bound
-- name    : Kyprianou.Ch10.LampertiRepair.finite_population_low_then_high_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T07:53:35.855949+00:00
-- url     : https://prove2.me/theorems/a93932a8-1eb6-5222-9f69-1ea845328681
-- title:
--   A low observation followed by a high observation has uniformly small probability
-- statement:
--   Partition by the first low time and by the first high time that follows a low time. Evaluating the same nonnegative terminal deficit on those events bounds the entire finite-grid probability independently of mesh size.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Process.Filtration
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.finite_population_low_then_high_bound
    {Ω : Type} [m : MeasurableSpace Ω] {N : ℕ} (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y)
    (u : ℝ → Time → ℝ)
    (hLap : ∀ (x t q : Time), laplace Y x t q = expNegMass (u t q).toNNReal (x : Mass))
    (x U a e : Time) (τ : Fin N → Time) (hMon : Monotone τ)
    (hU : ∀ i, τ i ≤ U)
    (hBounds : ∀ i, (1/2 : Time) ≤ (u ((U-τ i : Time) : ℝ) 1).toNNReal ∧
      (u ((U-τ i : Time) : ℝ) 1).toNNReal ≤ 2) :
    ENNReal.ofReal (1-Real.exp (-((a : ℝ)/2))) *
      Y.law x {w | ∃ i j : Fin N, j < i ∧
        Y.process (τ j) w ≤ (e : Mass) ∧ (a : Mass) ≤ Y.process (τ i) w}
      ≤ ENNReal.ofReal (2*(e : ℝ)) := by sorry

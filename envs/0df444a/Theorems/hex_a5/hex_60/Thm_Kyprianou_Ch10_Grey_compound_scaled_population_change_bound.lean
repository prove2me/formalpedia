-- Prove2me | Theorems.hex_a5.hex_60.Thm_Kyprianou_Ch10_Grey_compound_scaled_population_change_bound
-- name    : Kyprianou.Ch10.Grey.compound_scaled_population_change_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T17:04:24.04677+00:00
-- url     : https://prove2.me/theorems/a5605e52-0c64-5f50-ba95-5f23a81679c8
-- title:
--   Compound branching scaled populations increase and their change probability is bounded by the mean
-- statement:
--   The exact transition floor gives monotonicity, and its atom bounds the chance of any increase by the initial mass times the Poisson factor.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.compound_scaled_population_change_bound {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (c k : ℝ) (hk : 0 ≤ k)
    (x s t : Time)
    (hAtom : ∀ z : Time, let a := ((z : ℝ)*Real.exp (-c*(t : ℝ))).toNNReal
      (∀ᵐ y ∂transition Y t z, (a : Mass) ≤ y) ∧
      (transition Y t z) {(a : Mass)} = ENNReal.ofReal (Real.exp (-(z : ℝ)*k)))
    (hMean : Integrable (fun w => (Y.process s w).toReal) (Y.law x)) :
    let Z := fun (r : Time) w => ENNReal.ofReal (Real.exp (c*(r : ℝ))) * Y.process r w
    (∀ᵐ w ∂Y.law x, Z s w ≤ Z (s+t) w) ∧
    Y.law x {w | Z s w ≠ Z (s+t) w} ≤
      ENNReal.ofReal (k * ∫ w, (Y.process s w).toReal ∂Y.law x) := by sorry

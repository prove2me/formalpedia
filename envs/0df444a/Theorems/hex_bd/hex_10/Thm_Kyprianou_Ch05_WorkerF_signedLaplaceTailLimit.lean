-- Prove2me | Theorems.hex_bd.hex_10.Thm_Kyprianou_Ch05_WorkerF_signedLaplaceTailLimit
-- name    : Kyprianou.Ch05.WorkerF.signedLaplaceTailLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:50:12.445737+00:00
-- url     : https://prove2.me/theorems/bd10e79c-f1fa-48ce-b0cb-5b124b136ab3
-- title:
--   signedLaplaceTailLimit
-- statement:
--   Add the fixed nonnegative correction measure to the approximants, apply compactified Laplace convergence and subtract its tail. The resulting corrected limit is nonnegative.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.signedLaplaceTailLimit
    (N : ℝ → FiniteMeasure ℝ) (B D : FiniteMeasure ℝ) (C : ℝ≥0)
    (hmass : ∀ᶠ x in atTop, (N x).mass ≤ C)
    (hs : ∀ᶠ x in atTop, (N x : Measure ℝ) (Iio 0) = 0)
    (hB : (B : Measure ℝ) (Iio 0) = 0) (hD : (D : Measure ℝ) (Iio 0) = 0)
    (hL : ∀ n : ℕ, Tendsto
      (fun x => (∫⁻ z, ENNReal.ofReal (Real.exp (-(n : ℝ)*z)) ∂(N x : Measure ℝ)) +
        (∫⁻ z, ENNReal.ofReal (Real.exp (-(n : ℝ)*z)) ∂(D : Measure ℝ)))
      atTop (nhds (∫⁻ z, ENNReal.ofReal (Real.exp (-(n : ℝ)*z)) ∂(B : Measure ℝ))))
    (u : ℝ) (hu : (B : Measure ℝ) {u} = 0) :
    Tendsto (fun x => ((N x : Measure ℝ) (Ioi u)).toReal) atTop
      (nhds (((B : Measure ℝ) (Ioi u)).toReal - ((D : Measure ℝ) (Ioi u)).toReal)) ∧
    0 ≤ ((B : Measure ℝ) (Ioi u)).toReal - ((D : Measure ℝ) (Ioi u)).toReal := by
  sorry

-- Prove2me | Theorems.hex_79.hex_fb.Thm_chronologicalRangeEstimatorDyadicL2V1
-- name    : chronologicalRangeEstimatorDyadicL2V1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:33:41.426151+00:00
-- url     : https://prove2.me/theorems/79fbe4b5-e0f9-5c14-9ba8-917f2a4bccfd
-- title:
--   Closed-range estimator squared error from dyadic Laplace increments
-- statement:
--   For a real nondecreasing right-continuous path with pairwise independent dyadic increments and exponential Laplace moments on a surviving horizon, the chronological closed-range estimator has squared error at most the corresponding ladder-time rate.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.7

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic
import Mathlib.Topology.Instances.Real.Lemmas
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal Interval ENNReal BigOperators
set_option autoImplicit false

theorem chronologicalRangeEstimatorDyadicL2V1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℝ → Ω → ℝ) (hYm : ∀ t, Measurable (Y t))
    (s q C : ℝ) (hs : 0 < s) (hq : 0 ≤ q) (hC : 0 ≤ C)
    (hPath : ∀ᵐ w ∂P, Y 0 w = 0 ∧ Monotone (fun t => Y t w) ∧
      ∀ t ∈ Icc (0:ℝ) s, ContinuousWithinAt (fun r => Y r w) (Ici t) t)
    (hExp : ∀ (n : ℕ) (i : Fin ((2:ℕ)^n)),
      (∫ w, Real.exp (-q * (Y (s*((i.val+1:ℕ):ℝ)/(2:ℝ)^n) w -
        Y (s*(i.val:ℝ)/(2:ℝ)^n) w)) ∂P) = Real.exp (-C/(2:ℝ)^n))
    (hIndep : ∀ n, Pairwise (fun i j : Fin ((2:ℕ)^n) =>
      IndepFun (fun w => Y (s*((i.val+1:ℕ):ℝ)/(2:ℝ)^n) w - Y (s*(i.val:ℝ)/(2:ℝ)^n) w)
        (fun w => Y (s*((j.val+1:ℕ):ℝ)/(2:ℝ)^n) w - Y (s*(j.val:ℝ)/(2:ℝ)^n) w) P)) :
    let A (w : Ω) := ∫ x in 0..Y s w, q * Real.exp (-q *
      (x - sSup (closure ((fun r => Y r w) '' Icc 0 s) ∩ Iio x)))
    (∫⁻ w, ENNReal.ofReal ((A w - C)^2) ∂P) ≤ ENNReal.ofReal C := by sorry

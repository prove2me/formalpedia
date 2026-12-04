-- Prove2me | Theorems.hex_c3.hex_22.Thm_chronologicalRangeEstimatorLimitFromIncreasingRangesV1
-- name    : chronologicalRangeEstimatorLimitFromIncreasingRangesV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:22:31.521327+00:00
-- url     : https://prove2.me/theorems/c3224249-3fba-5eb7-8cbc-c5c11a176796
-- title:
--   Chronological range integral from increasing discrete approximations
-- statement:
--   The exponential range estimator for increasing nonnegative approximating sets with origin converges to the estimator of the closure of their union.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.7

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic
open Set Filter MeasureTheory
open scoped Topology Interval
set_option autoImplicit false

theorem chronologicalRangeEstimatorLimitFromIncreasingRangesV1
    (R : ℕ → Set ℝ) (hR : Monotone R) (h0 : ∀ n, 0 ∈ R n)
    (hPos : ∀ n, R n ⊆ Ici 0) (b q : ℝ) (hb : 0 ≤ b) (hq : 0 ≤ q) :
    Tendsto (fun n => ∫ x in 0..b,
      q * Real.exp (-q * (x - sSup (R n ∩ Iio x)))) atTop
      (𝓝 (∫ x in 0..b, q * Real.exp (-q * (x - sSup (closure (⋃ n, R n) ∩ Iio x))))) := by sorry

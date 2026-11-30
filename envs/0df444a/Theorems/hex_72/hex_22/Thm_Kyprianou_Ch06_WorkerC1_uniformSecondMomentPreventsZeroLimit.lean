-- Prove2me | Theorems.hex_72.hex_22.Thm_Kyprianou_Ch06_WorkerC1_uniformSecondMomentPreventsZeroLimit
-- name    : Kyprianou.Ch06.WorkerC1.uniformSecondMomentPreventsZeroLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:41:23.831159+00:00
-- url     : https://prove2.me/theorems/7222c841-9da0-55ac-9d53-772c7dc35a92
-- title:
--   Positive uniform expectation and bounded second moments preclude an almost surely zero limit
-- statement:
--   Nonnegative integrable random variables with a uniform strictly positive expected value lower bound and second moments bounded by two cannot converge almost surely to zero.
-- source:
--   Truncation and dominated convergence.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.uniformSecondMomentPreventsZeroLimit
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (Z : Nat → Omega → Real) (a : Real) (ha : 0 < a)
    (hZ : ∀ n, Integrable (Z n) P ∧ Integrable (fun w => (Z n w)^2) P)
    (hn : ∀ n w, 0 ≤ Z n w)
    (hm : ∀ n, a ≤ ∫ w, Z n w ∂P)
    (hsq : ∀ n, (∫ w, (Z n w)^2 ∂P) ≤ 2) :
    ¬ (∀ᵐ w ∂P, Tendsto (fun n => Z n w) atTop (nhds 0)) := by
  sorry

-- Prove2me | Theorems.hex_93.hex_18.Thm_Kyprianou_Ch06_WorkerC1_integralOfDominatedNonnegativeSeries
-- name    : Kyprianou.Ch06.WorkerC1.integralOfDominatedNonnegativeSeries
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T08:03:31.647435+00:00
-- url     : https://prove2.me/theorems/93183d44-730c-51eb-9e73-8f2acf3a249f
-- title:
--   Integral of a nonnegative series with summable deterministic envelope
-- statement:
--   A measurable nonnegative countable family dominated by a summable deterministic family on a probability space is termwise integrable, has summable expectations and admits interchange of sum and expectation.
-- source:
--   Dominated series integration.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.integralOfDominatedNonnegativeSeries
    {Omega I : Type} [MeasurableSpace Omega] [Countable I]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (f : I → Omega → Real) (b : I → Real) (hb : Summable b)
    (hfm : ∀ i, Measurable (f i)) (hfn : ∀ i w, 0 ≤ f i w)
    (hbn : ∀ i, 0 ≤ b i) (hbound : ∀ i w, f i w ≤ b i) :
    (∀ i, Integrable (f i) P) ∧
    Summable (fun i => ∫ w, f i w ∂P) ∧
    (∫ w, ∑' i, f i w ∂P) = ∑' i, ∫ w, f i w ∂P := by
  sorry

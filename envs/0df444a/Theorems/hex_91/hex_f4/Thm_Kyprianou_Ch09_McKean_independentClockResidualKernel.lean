-- Prove2me | Theorems.hex_91.hex_f4.Thm_Kyprianou_Ch09_McKean_independentClockResidualKernel
-- name    : Kyprianou.Ch09.McKean.independentClockResidualKernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:31:32.375539+00:00
-- url     : https://prove2.me/theorems/91f42284-fd80-5fc5-8be7-1b6edc1a5209
-- title:
--   Integrating over an independent residual clock at a measurable time mark
-- statement:
--   Attach an independent extended-time law whose restriction above any finite t, shifted by t, equals a(t) times its original law. At any measurable finite time mark T, the expectation of an arbitrary nonnegative measurable test of the remaining clock, gated by survival to T, is the test expectation under a fresh clock multiplied by a(T).
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.WithTop

open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Integrating an independently sampled horizon after a measurable finite
time mark leaves a fresh horizon with the appropriate survival prefactor.
Tonelli gives the result for any nonnegative measurable test, not just a
bounded one. -/

theorem Kyprianou.Ch09.McKean.independentClockResidualKernel {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (M : Measure (WithTop ℝ≥0)) [IsFiniteMeasure M]
    (a : ℝ≥0 → ℝ≥0∞)
    (hResidual : ∀ t : ℝ≥0,
      (M.restrict (Ioi (t : WithTop ℝ≥0))).map
        (fun u : WithTop ℝ≥0 => u - (t : WithTop ℝ≥0)) = a t • M)
    (T : Ω → ℝ≥0) (hT : Measurable T)
    (H : Ω × WithTop ℝ≥0 → ℝ≥0∞) (hH : Measurable H) :
    let B := {p : Ω × WithTop ℝ≥0 | (T p.1 : WithTop ℝ≥0) < p.2}
    (∫⁻ p, B.indicator (fun z => H (z.1, z.2 - (T z.1 : WithTop ℝ≥0))) p
      ∂(μ.prod M)) =
    ∫⁻ ω, a (T ω) * (∫⁻ u, H (ω, u) ∂M) ∂μ := by sorry

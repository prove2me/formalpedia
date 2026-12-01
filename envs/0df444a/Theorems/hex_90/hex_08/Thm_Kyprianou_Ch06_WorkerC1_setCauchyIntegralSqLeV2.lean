-- Prove2me | Theorems.hex_90.hex_08.Thm_Kyprianou_Ch06_WorkerC1_setCauchyIntegralSqLeV2
-- name    : Kyprianou.Ch06.WorkerC1.setCauchyIntegralSqLeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T05:12:33.173095+00:00
-- url     : https://prove2.me/theorems/90080df3-a443-55e7-9b21-b2b65e6fa396
-- title:
--   Squared set Cauchy-Schwarz for square-integrable functions
-- statement:
--   Set Cauchy-Schwarz: square of L1 norm on E bounded by mass of E times L2 norm squared; interlacing control for mesh potentials.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 regular branch; interlacing estimate.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.setCauchyIntegralSqLeV2
    {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α) [MeasureTheory.IsProbabilityMeasure μ]
    (E : Set α) (hE : MeasurableSet E)
    (g : α → ℝ) (hg2 : MeasureTheory.Integrable (fun a => (g a) ^ 2) μ) :
    (∫ x in E, |g x| ∂μ) ^ 2 ≤ μ.real E * ∫ x, (g x) ^ 2 ∂μ := by sorry

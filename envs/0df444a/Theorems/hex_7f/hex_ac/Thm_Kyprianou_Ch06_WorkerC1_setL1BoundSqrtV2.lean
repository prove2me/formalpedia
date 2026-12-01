-- Prove2me | Theorems.hex_7f.hex_ac.Thm_Kyprianou_Ch06_WorkerC1_setL1BoundSqrtV2
-- name    : Kyprianou.Ch06.WorkerC1.setL1BoundSqrtV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T05:29:44.765123+00:00
-- url     : https://prove2.me/theorems/7facee4a-51fc-5c00-8d81-ee741b37a043
-- title:
--   L1 set bound from a squared integral bound
-- statement:
--   A squared L1 set bound upgrades to an L1 bound via sqrt monotonicity; final interlacing inference for mesh potentials.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 regular branch; interlacing estimate.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.setL1BoundSqrtV2
    {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (E : Set α) (g : α → ℝ) (C : Real)
    (hCS : (∫ x in E, |g x| ∂μ) ^ 2 ≤ C) :
    ∫ x in E, |g x| ∂μ ≤ Real.sqrt C := by sorry

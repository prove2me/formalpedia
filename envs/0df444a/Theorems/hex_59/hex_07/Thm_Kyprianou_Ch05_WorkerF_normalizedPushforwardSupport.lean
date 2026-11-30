-- Prove2me | Theorems.hex_59.hex_07.Thm_Kyprianou_Ch05_WorkerF_normalizedPushforwardSupport
-- name    : Kyprianou.Ch05.WorkerF.normalizedPushforwardSupport
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:53:45.874836+00:00
-- url     : https://prove2.me/theorems/59076593-1ca0-49aa-ae12-fa915c5b896a
-- title:
--   normalizedPushforwardSupport
-- statement:
--   Nonnegative support of a normalised pushforward follows from a.e. nonnegativity on the restriction.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.normalizedPushforwardSupport
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (E : Set Ω) (f : Ω → ℝ)
    (hf : AEMeasurable f (P.restrict E))
    (hn : ∀ᵐ w ∂P.restrict E, 0 ≤ f w) :
    ((P E)⁻¹ • Measure.map f (P.restrict E)) (Iio 0) = 0  := by
  sorry

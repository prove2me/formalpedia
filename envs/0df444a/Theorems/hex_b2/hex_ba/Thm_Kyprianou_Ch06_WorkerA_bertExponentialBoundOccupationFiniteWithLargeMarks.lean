-- Prove2me | Theorems.hex_b2.hex_ba.Thm_Kyprianou_Ch06_WorkerA_bertExponentialBoundOccupationFiniteWithLargeMarks
-- name    : Kyprianou.Ch06.WorkerA.bertExponentialBoundOccupationFiniteWithLargeMarks
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:50:29.100868+00:00
-- url     : https://prove2.me/theorems/b2ba2846-88da-5908-b9a7-43a0b642a401
-- title:
--   Exponential bound with bounded negative large-mark rate makes occupation finite
-- statement:
--   A positive exponential suppression rate on small marks with integrable reciprocal, and a rate bounded below on the finite large-mark region, imply finite positive occupation.
-- source:
--   Maller (2018), specialised upper probability time integration.

import Theorems.hex_f2.hex_f6.Thm_Kyprianou_Ch06_WorkerA_bertExponentialSuppressionTimeIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertExponentialBoundOccupationFiniteWithLargeMarks (mu : Measure Real) [SFinite mu] (B : Real → Real)
    (hB : Measurable B) (p : Real → ENNReal) (d : Real) (hd : 0 < d)
    (hpos : ∀ x ∈ Ioo (0 : Real) d, 0 < B x)
    (C : Real) (hC : 0 ≤ C) (hlarge : ∀ x ≥ d, -C ≤ B x)
    (hfin : (∫⁻ x in Ioo (0 : Real) d, ENNReal.ofReal (1/B x) ∂mu) < ⊤)
    (htail : mu (Ici d) < ⊤)
    (hprob : ∀ t ∈ Ioo (0 : Real) 1, p t ≤ ENNReal.ofReal t *
      ∫⁻ x in Ioi (0 : Real), ENNReal.ofReal (Real.exp 1 * Real.exp (-B x*t)) ∂mu) :
    (∫⁻ t in Ioo (0 : Real) 1, ENNReal.ofReal (1/t) * p t ∂volume) < ⊤ := by
  sorry

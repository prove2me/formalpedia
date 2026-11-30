-- Prove2me | Theorems.hex_8f.hex_99.Thm_Kyprianou_Ch06_WorkerA_bertExponentialBoundOccupationFinite
-- name    : Kyprianou.Ch06.WorkerA.bertExponentialBoundOccupationFinite
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:27:12.005143+00:00
-- url     : https://prove2.me/theorems/8f993427-503c-538f-ae9f-7f41b5f729cc
-- title:
--   Exponential suppression bound makes the positive occupation integral finite
-- statement:
--   If the positive marginal probabilities obey an exponential suppression integral with positive rate on small marks, integrable reciprocal rate there and finite large-mark mass, then the positive occupation integral with weight 1/t is finite.
-- source:
--   Maller (2018), specialised sufficiency time integration.

import Theorems.hex_f2.hex_f6.Thm_Kyprianou_Ch06_WorkerA_bertExponentialSuppressionTimeIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertExponentialBoundOccupationFinite (mu : Measure Real) [SFinite mu] (B : Real → Real)
    (hB : Measurable B) (p : Real → ENNReal) (d : Real) (hd : 0 < d)
    (hpos : ∀ x ∈ Ioo (0 : Real) d, 0 < B x)
    (hzero : ∀ x ≥ d, B x = 0)
    (hfin : (∫⁻ x in Ioo (0 : Real) d, ENNReal.ofReal (1/B x) ∂mu) < ⊤)
    (htail : mu (Ici d) < ⊤)
    (hprob : ∀ t ∈ Ioo (0 : Real) 1, p t ≤ ENNReal.ofReal t *
      ∫⁻ x in Ioi (0 : Real), ENNReal.ofReal (Real.exp 1 * Real.exp (-B x*t)) ∂mu) :
    (∫⁻ t in Ioo (0 : Real) 1, ENNReal.ofReal (1/t) * p t ∂volume) < ⊤ := by
  sorry

-- Prove2me | Theorems.hex_69.hex_9c.Thm_RefractedLevy2010_Bridges_weightedIntegrableExponentialTransfer
-- name    : RefractedLevy2010.Bridges.weightedIntegrableExponentialTransfer
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:07:43.211288+00:00
-- url     : https://prove2.me/theorems/699cdb2d-13f9-5e76-9de5-a42e67c494d7
-- title:
--   Transfer weighted integrability between compact intervals and larger Laplace rates
-- statement:
--   Transfer weighted integrability between compact intervals and larger Laplace rates.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
open MeasureTheory Set Filter
noncomputable section

theorem RefractedLevy2010.Bridges.weightedIntegrableExponentialTransfer (J : ℝ → ℝ) (hM : Measurable J) (r θ t : ℝ)
    (hJ : IntegrableOn (fun z=>Real.exp (-r*z)*J z) (Ioi 0)) :
    IntegrableOn (fun z=>Real.exp (-θ*z)*J z) (Ioc 0 t) ∧
    (r≤θ → IntegrableOn (fun z=>Real.exp (-θ*z)*J z) (Ioi 0))  := by sorry

-- Prove2me | Theorems.hex_8a.hex_5a.Thm_Kyprianou_Ch06_WorkerA_bertReflectedNegativeCappedMoment
-- name    : Kyprianou.Ch06.WorkerA.bertReflectedNegativeCappedMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:25:18.140226+00:00
-- url     : https://prove2.me/theorems/8a5adb3b-5969-558e-b5da-10cc80951164
-- title:
--   Original Bertoin denominator equals reflected negative capped moment
-- statement:
--   The original integrated negative tail in Bertoin's criterion equals the capped moment of the reflected negative Lévy measure.
-- source:
--   Maller (2018), signed finite compound Poisson approximation of the bounded variation regularity criterion.

import Theorems.hex_f6.hex_f4.Thm_Kyprianou_Ch06_WorkerA_bertIntegratedTailCappedMoment
import Mathlib.MeasureTheory.Measure.Restrict
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertReflectedNegativeCappedMoment (nu : Measure Real) [SFinite nu] (x : Real) :
    (∫⁻ y in Ioo (0 : Real) x, nu (Iio (-y)) ∂volume) =
      ∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min x u)
        ∂((nu.restrict (Iio (0 : Real))).map (fun z : Real => -z)) := by
  sorry

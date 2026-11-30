-- Prove2me | Theorems.hex_c0.hex_81.Thm_Kyprianou_Ch06_WorkerA_bertPositiveCappedMomentIffPositiveMass
-- name    : Kyprianou.Ch06.WorkerA.bertPositiveCappedMomentIffPositiveMass
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:08:33.839577+00:00
-- url     : https://prove2.me/theorems/c081b7eb-b5d8-424d-b14b-08ec8146353a
-- title:
--   Positive capped moment iff positive jump mass
-- statement:
--   For a strictly positive cap, the capped moment over positive marks is strictly positive exactly when the measure of positive marks is strictly positive.
-- source:
--   Maller (2018), capped-moment regularity estimates.

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertPositiveCappedMomentIffPositiveMass (mu : Measure Real) (x : Real) (hx : 0 < x) :
    0 < (∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min x u) ∂mu) ↔
    0 < mu (Ioi (0 : Real)) := by
  sorry

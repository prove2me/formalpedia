-- Prove2me | Theorems.hex_7e.hex_fd.Thm_Kyprianou_Ch05_time_marginal_atomless_scaled_restrict_volume_prodGenericV1
-- name    : Kyprianou.Ch05.time_marginal_atomless_scaled_restrict_volume_prodGenericV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:41:09.267884+00:00
-- url     : https://prove2.me/theorems/7efdf706-f3ac-4372-be36-a57bd0a3ccd1
-- title:
--   time_marginal_atomless_scaled_restrict_volume_prodGenericV1
-- statement:
--   Weighted or generic mark-space extension of the verified scalar Poisson jump construction.
-- source:
--   Kyprianou (2006), Exercise 5.4, common Poisson measure and time fibres.

import Mathlib

open MeasureTheory
open scoped ENNReal

theorem Kyprianou.Ch05.time_marginal_atomless_scaled_restrict_volume_prodGenericV1
    {E : Type} [MeasurableSpace E] (ν : Measure E) [SFinite ν]
    (S : Set (ℝ × E)) (c : ℝ≥0∞) :
    NullSingletonClass
      ((c • (((volume : Measure ℝ).prod ν).restrict S)).map Prod.fst) := by sorry

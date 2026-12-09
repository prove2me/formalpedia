-- Prove2me | Theorems.hex_ab.hex_4d.Thm_Noba2021_Bridges_stieltjesDominationRemoveSingularCharge
-- name    : Noba2021.Bridges.stieltjesDominationRemoveSingularCharge
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:21:55.9893+00:00
-- url     : https://prove2.me/theorems/ab4db87d-6f4e-534c-b1fd-693cc8951a3a
-- title:
--   Remove a singular charge from the upper bound on a measure
-- statement:
--   A cash measure dominated by jump mass plus a singular opposite cash measure is already dominated by the jump mass.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.stieltjesDominationRemoveSingularCharge {α : Type} [MeasurableSpace α] (R L D : Measure α)
    (h : R≤D+L) (hS : R ⟂ₘ L) : R≤D := by sorry

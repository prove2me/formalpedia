-- Prove2me | Theorems.hex_a0.hex_d8.Thm_Noba2021_Bridges_runningLowerRegulatorVariationBound
-- name    : Noba2021.Bridges.runningLowerRegulatorVariationBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:21:56.199518+00:00
-- url     : https://prove2.me/theorems/a0d8c320-eb6c-5b85-8c1c-802e9d6b596c
-- title:
--   Lower regulator growth bounded by the downward driver variation and dividends
-- statement:
--   Compare the running deficit on a new time interval to the previously accumulated lower regulator.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem Noba2021.Bridges.runningLowerRegulatorVariationBound (Y L R D : ℝ → ℝ)
    (hR : ∀ t : ℝ, R t=⨆ u : Iic t, max 0 (L u-Y u))
    (hBound : ∀ t : ℝ, BddAbove (range (fun u : Iic t => max 0 (L u-Y u))))
    (hL : Monotone L) (hD : Monotone D)
    (hY : ∀ s t : ℝ, s≤t → Y s-Y t≤D t-D s)
    (s t : ℝ) (hst : s≤t) :
    R t-R s≤D t-D s+L t-L s := by sorry

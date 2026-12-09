-- Prove2me | Theorems.hex_c0.hex_9c.Thm_Noba2021_Bridges_runningLowerRegulatorAtomicBound
-- name    : Noba2021.Bridges.runningLowerRegulatorAtomicBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:25.93437+00:00
-- url     : https://prove2.me/theorems/c09cd26d-8b96-59d5-88e3-3f8e0cfb8330
-- title:
--   Running lower reserve regulator increments inherit negative jump domination
-- statement:
--   Use the lower fixed point and bound each new running maximum by the negative jump mass and upper regulator increment.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.runningLowerRegulatorAtomicBound (Y L R : ℝ → ℝ)
    (hR : ∀ t : ℝ, R t=⨆ u : Iic t, max 0 (L u-Y u))
    (hBound : ∀ t : ℝ, BddAbove (range (fun u : Iic t => max 0 (L u-Y u))))
    (hL : Monotone L) (D : Measure ℝ) [IsFiniteMeasure D]
    (s t : ℝ) (hst : s ≤ t)
    (hY : ∀ u∈Icc s t, Y s-Y u ≤ (D (Ioc s u)).toReal) :
    R t-R s ≤ (D (Ioc s t)).toReal+L t-L s := by sorry

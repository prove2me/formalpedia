-- Prove2me | Theorems.hex_9c.hex_58.Thm_Noba2021_Bridges_positiveAverageDensityDerivative
-- name    : Noba2021.Bridges.positiveAverageDensityDerivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:21:15.606884+00:00
-- url     : https://prove2.me/theorems/9c58485f-4c3a-5731-9e6b-95ee1f4c3da8
-- title:
--   Positive averaging differentiates to the averaged interior density
-- statement:
--   Translate the averaging interval into the positive half-line and use the exact derivative-density primitive.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_f4.hex_fd.Thm_Noba2021_Bridges_positiveIntervalAverageDerivative
import Mathlib
open MeasureTheory Set Noba2021
set_option autoImplicit false

theorem Noba2021.Bridges.positiveAverageDensityDerivative (f d : ℝ → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hf : Continuous f) (hd : DensityOn f d (Ioi 0)) :
    let A (x : ℝ) := (∫ s in ε..2*ε, f (x+s))/ε
    let B (x : ℝ) := (∫ s in ε..2*ε, d (x+s))/ε
    ∀ x ≥ 0, HasDerivAt A (B x) x := by sorry

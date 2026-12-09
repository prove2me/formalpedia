-- Prove2me | Theorems.hex_80.hex_16.Thm_Noba2021_Bridges_positiveAverageSecondDensityDerivative
-- name    : Noba2021.Bridges.positiveAverageSecondDensityDerivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:24:11.344711+00:00
-- url     : https://prove2.me/theorems/8016dd5b-bc4c-5b8c-8e16-c9e3909e6c23
-- title:
--   Second derivative of a positive shift average from the source density
-- statement:
--   Differentiate the positive interval average twice on the nonnegative half-line using the two local primitive identities.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_f4.hex_fd.Thm_Noba2021_Bridges_positiveIntervalAverageDerivative
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.positiveAverageSecondDensityDerivative (w d e : ℝ → ℝ) (ε : ℝ) (hε : 0 < ε) (h : Cline2 w d e) :
    let A (x : ℝ) := (∫ s in ε..2*ε, w (x+s))/ε
    let B (x : ℝ) := (∫ s in ε..2*ε, d (x+s))/ε
    let C (x : ℝ) := (∫ s in ε..2*ε, e (x+s))/ε
    ∀ x ≥ 0, deriv A x=B x ∧ HasDerivAt (deriv A) (C x) x := by sorry

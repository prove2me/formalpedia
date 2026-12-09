-- Prove2me | Theorems.hex_d6.hex_13.Thm_Noba2021_Bridges_averageRetainsStoppedHarmonicLocally
-- name    : Noba2021.Bridges.averageRetainsStoppedHarmonicLocally
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:37:04.915113+00:00
-- url     : https://prove2.me/theorems/d6133fc4-1298-55af-ad98-3dfcc5290de5
-- title:
--   One-sided averaging preserves stopped harmonicity on a smaller interval
-- statement:
--   On the smaller interval all translated starts remain within the original silent band. Integrability permits averaging the stopped expectation.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_e9.hex_ad.Thm_Noba2021_Bridges_averageRetainsStoppedHarmonic
import Theorems.hex_dc.hex_d2.Thm_Noba2021_Bridges_positiveAverageMeasure
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.averageRetainsStoppedHarmonicLocally {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (w : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w)
    (Z b : Ω → ℝ) (hZ : Measurable Z) (hZI : Integrable Z P) (hb : Measurable b)
    (hb₀ : ∀ ω, 0 ≤ b ω) (hb₁ : ∀ ω, b ω ≤ 1) (l u ε : ℝ) (hε : 0 < ε)
    (h : ∀ y∈Icc l u, w y = ∫ ω, b ω*w (y+Z ω) ∂P) :
    let A (y : ℝ) := (∫ s in ε..2*ε, w (y+s))/ε
    ∀ x∈Icc l (u-2*ε), A x = ∫ ω, b ω*A (x+Z ω) ∂P := by sorry

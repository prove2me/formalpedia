-- Prove2me | Theorems.hex_7b.hex_c5.Thm_Mata2024_Bridges_stitchedStieltjesCDF
-- name    : Mata2024.Bridges.stitchedStieltjesCDF
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:47:53.88185+00:00
-- url     : https://prove2.me/theorems/7bc5d2fb-547a-5f6e-923e-adcbc56f36fd
-- title:
--   Finite prefix formula for stitched regulator cash
-- statement:
--   The sum of shifted half-open segment measures equals the completed regulator left limits plus the running regulator on the active leg.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.stitchedStieltjesCDF (A : ℕ → StieltjesFunction ℝ) (hA : ∀ n t, t < 0 → A n t = 0)
    (τ : ℕ → ℝ) (hτ : StrictMono τ) (t : ℝ) (N : ℕ) (hN₁ : τ N ≤ t) (hN₂ : t < τ (N+1)) :
    let μ := Measure.sum (fun n => ((A n).measure.restrict (Iio (τ (n+1)-τ n))).map (fun s => τ n+s))
    μ (Iic t) = ENNReal.ofReal ((∑ n ∈ Finset.range N, leftLim (A n) (τ (n+1)-τ n)) +
      A N (t-τ N)) := by sorry

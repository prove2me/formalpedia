-- Prove2me | Theorems.hex_72.hex_e4.Thm_AvramDividend_Classical_avram_locmoll_band_source_corrected_cost_identity
-- name    : AvramDividend.Classical.avram_locmoll_band_source_corrected_cost_identity
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T10:16:34.184135+00:00
-- url     : https://prove2.me/theorems/72e44dd9-3046-53d7-b95b-757734665c7a
-- title:
--   Actual physical source row equals corrected terminal difference plus eligible cell costs
-- statement:
--   Actual physical source row equals corrected terminal difference plus eligible cell costs
-- source:
--   Capped stopped source uniform envelope

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_band_source_corrected_cost_identity
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (x q : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (θ : ℝ≥0) (f : ℝ → ℝ)
    (v : ℕ → ℝ≥0) (N : ℕ) (hv : Monotone v) (h0 : v 0 = 0) (hN : v N = θ) :
    let Y : ℝ≥0 → ℝ := fun r => x + X.X r ω - rightLimit D r ω
    let B : ℝ≥0 → ℝ := fun r =>
      if r = θ ∧ ¬ (r = 0 ∨ (r : ℝ≥0∞) < ruinTime X x D ω)
      then riskProcess X x D r ω else Y r
    let E : ℝ≥0 → ℝ := fun r => Real.exp (-(q * (r : ℝ)))
    let Z : ℕ → ℝ := fun i => x + X.X (v (i+1)) ω - rightLimit D (v i) ω
    let S : ℝ := ∑ i ∈ Finset.range N,
      ((E (v (i+1)) - E (v i)) * f (Y (v i)) + E (v (i+1)) * (f (Z i) - f (Y (v i))))
    let Cost : ℝ := ∑ i ∈ Finset.range N,
      if v i < v (i+1) then E (v (i+1)) * (f (Z i) - f (B (v (i+1)))) else 0
    S = E θ * f (B θ) - E 0 * f (Y 0) + Cost := by sorry

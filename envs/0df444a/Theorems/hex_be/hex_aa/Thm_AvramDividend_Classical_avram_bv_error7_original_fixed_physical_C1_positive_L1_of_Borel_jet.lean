-- Prove2me | Theorems.hex_be.hex_aa.Thm_AvramDividend_Classical_avram_bv_error7_original_fixed_physical_C1_positive_L1_of_Borel_jet
-- name    : AvramDividend.Classical.avram_bv_error7_original_fixed_physical_C1_positive_L1_of_Borel_jet
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-06T19:11:45.478172+00:00
-- url     : https://prove2.me/theorems/beaafc59-5c49-48dd-bf4c-e5ba4f281066
-- title:
--   Original fixed stopped-grid physical Taylor positive error vanishes in mean from Borel candidate jet
-- statement:
--   For actual bounded-variation X with Standing and original admissible D, on any deterministic physical grid with a stopped prefix endpoint at most T≤1, the true discounted original C1 Taylor error has integrable positive part and expected positive part converging to zero. Assume its samplewise compact C1 band and eventual small Y increment conditions; Lipschitz/derivative constants on the band; and Borel measurability of w and deriv w. The source-specific deterministic-grid theorem proves measurability of the actual X/D/J/Y finite Taylor sum, while the already Proved variable-endpoint BV mass DCT theorem proves integrability and expectation convergence. Thus no separate a.e. measurability assumption on Err is required, and no signed BV prebudget is used.
-- source:
--   Source-complete deterministic physical-grid adapter composing accepted 32541007 and new original deterministic error meas theorem. Supports original stopped-grid positive-error component of 2bc848f9.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_32.hex_54.Thm_AvramDividend_Classical_avram_bv_error7_original_variable_endpoint_C1_positive_error_L1
import Theorems.hex_ea.hex_f2.Thm_AvramDividend_Classical_avram_bv_error7_original_fixed_physical_Taylor_error_aestronglyMeasurable
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal BigOperators
noncomputable section

theorem AvramDividend.Classical.avram_bv_error7_original_fixed_physical_C1_positive_L1_of_Borel_jet
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing) (hBV : X.BoundedVariation)
    (x : ℝ) (C : ℝ≥0∞)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (w : ℝ → ℝ) (hwMeas : Measurable w)
    (hDerivMeas : Measurable (deriv w))
    (hwC1 : ContDiffOn ℝ 1 w
      {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hOpen : IsOpen {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (a b : ℝ)
    (hBand : Set.Icc a b ⊆
      {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (L : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ y ∈ Set.Icc a b, ∀ z ∈ Set.Icc a b,
      |w z - w y| ≤ L * |z - y|)
    (hDeriv : ∀ y ∈ Set.Icc a b, |deriv w y| ≤ L)
    (q : ℝ) (hq : 0 ≤ q) (T : ℝ≥0) (hT : T ≤ 1)
    (u : ℕ → ℕ → ℝ≥0) (k : ℕ → ℕ)
    (hGrid : ∀ m, u m 0 = 0 ∧ u m (k m) ≤ T ∧
      (∀ i, i < k m → u m i ≤ u m (i + 1)))
    (Err : ℕ → Ω → ℝ)
    (hSource : ∀ m ω, Err m ω =
      (let J : ℝ≥0 → ℝ := fun t =>
        ∑' v : ℝ≥0, if 0 < v ∧ v ≤ t then
          Function.leftLim (fun r : ℝ≥0 => X.X r ω) v - X.X v ω
        else 0
       let Y : ℝ≥0 → ℝ := fun t => X.X t ω + J t
       let z : ℕ → ℝ := fun i =>
         x + X.X (u m i) ω - rightLimit D (u m i) ω
       let c : ℕ → ℝ := fun i => Y (u m (i + 1)) - Y (u m i)
       ∑ i ∈ Finset.range (k m),
         Real.exp (-(q * (u m i : ℝ))) *
           (w (z i + c i) - w (z i) - deriv w (z i) * c i)))
    (hPath : ∀ᵐ ω ∂P,
      (let J : ℝ≥0 → ℝ := fun t =>
        ∑' v : ℝ≥0, if 0 < v ∧ v ≤ t then
          Function.leftLim (fun r : ℝ≥0 => X.X r ω) v - X.X v ω
        else 0
       let Y : ℝ≥0 → ℝ := fun t => X.X t ω + J t
       let z : ℕ → ℕ → ℝ := fun m i =>
         x + X.X (u m i) ω - rightLimit D (u m i) ω
       let c : ℕ → ℕ → ℝ := fun m i =>
         Y (u m (i + 1)) - Y (u m i)
       (∀ m i, i < k m →
         Set.uIcc (z m i) (z m i + c m i) ⊆ Set.Icc a b) ∧
       (∀ δ : ℝ, 0 < δ →
         ∀ᶠ m in Filter.atTop, ∀ i, i < k m → |c m i| < δ)))
    :
    (∀ m, Integrable (fun ω => max (Err m ω) 0) P) ∧
    Tendsto (fun m => ∫ ω, max (Err m ω) 0 ∂P)
      atTop (nhds (0 : ℝ)) := by sorry

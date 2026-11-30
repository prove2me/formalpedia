-- Prove2me | Theorems.hex_cb.hex_43.Thm_AvramDividend_Classical_avram_bv_error7_original_variable_endpoint_event_exhaustion_positive_L1
-- name    : AvramDividend.Classical.avram_bv_error7_original_variable_endpoint_event_exhaustion_positive_L1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-06T18:02:59.425448+00:00
-- url     : https://prove2.me/theorems/cb438894-cbf5-4c34-bcfc-533fb0e4f4f6
-- title:
--   Original variable-endpoint C1 positive-error absorption under exhausting BV source localisation
-- statement:
--   For the genuine original bounded-variation spectrally negative Levy process X and admissible dividend strategy D, every sample-dependent stopped physical grid with last endpoint bounded by T has its actual discounted C1 Taylor source error positive expectation converging to zero. Interior localisation bands can vary with the exhausting event index. On each fixed event the original fine-cell and source-variation hypotheses give L1 convergence; outside the event a uniform original BV source-mass bound controls the positive error. Full positive-error integrability is derived from a single event's masked integrability, a.e. strong measurability, and original BV source-mass integrability, rather than assumed. No signed or prebudget theorem is imported. The off-event source domination and appropriate contact/cap control remain explicit source-instantiation obligations.
-- source:
--   Source-specific composition of avram_bv_error7 original event variable-prefix positive-error L1 and original source-mass event-tail absorption. Conditional adapter toward stopped-grid Fatou.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_41.hex_44.Thm_AvramDividend_Classical_avram_bv_error7_original_variable_prefix_event_positive_error_L1
import Theorems.hex_ea.hex_4f.Thm_AvramDividend_Classical_avram_bv_error7_original_positive_error_event_tail_absorption
import Theorems.hex_32.hex_0c.Thm_AvramDividend_Classical_avram_bv_error7_original_event_local_and_BV_tail_positive_integrable
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal BigOperators Classical
noncomputable section

theorem AvramDividend.Classical.avram_bv_error7_original_variable_endpoint_event_exhaustion_positive_L1
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : X.BoundedVariation)
    (x : ℝ) (C : ℝ≥0∞)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (w : ℝ → ℝ)
    (hwC1 : ContDiffOn ℝ 1 w
      {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hOpen : IsOpen {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (a b L : ℕ → ℝ)
    (hBand : ∀ n, Set.Icc (a n) (b n) ⊆
      {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hL : ∀ n, 0 ≤ L n)
    (hLip : ∀ n, ∀ y ∈ Set.Icc (a n) (b n),
      ∀ z ∈ Set.Icc (a n) (b n),
        |w z - w y| ≤ L n * |z - y|)
    (hDeriv : ∀ n, ∀ y ∈ Set.Icc (a n) (b n),
      |deriv w y| ≤ L n)
    (q : ℝ) (hq : 0 ≤ q) (T : ℝ≥0) (hT : T ≤ 1)
    (u : ℕ → Ω → ℕ → ℝ≥0) (k : ℕ → Ω → ℕ)
    (hGrid : ∀ m ω, u m ω 0 = 0 ∧ u m ω (k m ω) ≤ T ∧
      (∀ i, i < k m ω → u m ω i ≤ u m ω (i + 1)))
    (s : ℕ → Set Ω) (hs : ∀ n, MeasurableSet (s n))
    (hExhaust : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ s n)
    (Err : ℕ → Ω → ℝ)
    (hSource : ∀ m ω, Err m ω =
      (let J : ℝ≥0 → ℝ := fun t =>
        ∑' v : ℝ≥0, if 0 < v ∧ v ≤ t then
          Function.leftLim (fun r : ℝ≥0 => X.X r ω) v - X.X v ω
        else 0
       let Y : ℝ≥0 → ℝ := fun t => X.X t ω + J t
       let z : ℕ → ℝ := fun i =>
         x + X.X (u m ω i) ω - rightLimit D (u m ω i) ω
       let c : ℕ → ℝ := fun i => Y (u m ω (i + 1)) - Y (u m ω i)
       ∑ i ∈ Finset.range (k m ω),
         Real.exp (-(q * (u m ω i : ℝ))) *
           (w (z i + c i) - w (z i) - deriv w (z i) * c i)))
    (hPath : ∀ n, ∀ᵐ ω ∂P, ω ∈ s n →
      (let J : ℝ≥0 → ℝ := fun t =>
        ∑' v : ℝ≥0, if 0 < v ∧ v ≤ t then
          Function.leftLim (fun r : ℝ≥0 => X.X r ω) v - X.X v ω
        else 0
       let Y : ℝ≥0 → ℝ := fun t => X.X t ω + J t
       let z : ℕ → ℕ → ℝ := fun m i =>
         x + X.X (u m ω i) ω - rightLimit D (u m ω i) ω
       let c : ℕ → ℕ → ℝ := fun m i =>
         Y (u m ω (i + 1)) - Y (u m ω i)
       (∀ m i, i < k m ω →
         Set.uIcc (z m i) (z m i + c m i) ⊆ Set.Icc (a n) (b n)) ∧
       (∀ δ : ℝ, 0 < δ →
         ∀ᶠ m in Filter.atTop, ∀ i, i < k m ω → |c m i| < δ)))
    (hMaskedMeas : ∀ n m, AEStronglyMeasurable
      (fun ω => if ω ∈ s n then Err m ω else 0) P)
    (hPosMeas : ∀ m, AEStronglyMeasurable
      (fun ω => max (Err m ω) 0) P)
    (K : ℝ) (hK : 0 ≤ K)
    (hOutside : ∀ n m, ∀ᵐ ω ∂P, ω ∉ s n →
      max (Err m ω) 0 ≤
        K * (|X.drift| * (T : ℝ) +
          |(T : ℝ) * X.drift - X.X T ω|)) :
    Tendsto (fun m => ∫ ω, max (Err m ω) 0 ∂P)
      atTop (nhds (0 : ℝ)) := by sorry

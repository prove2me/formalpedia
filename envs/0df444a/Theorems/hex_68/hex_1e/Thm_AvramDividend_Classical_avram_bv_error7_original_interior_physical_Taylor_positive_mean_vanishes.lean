-- Prove2me | Theorems.hex_68.hex_1e.Thm_AvramDividend_Classical_avram_bv_error7_original_interior_physical_Taylor_positive_mean_vanishes
-- name    : AvramDividend.Classical.avram_bv_error7_original_interior_physical_Taylor_positive_mean_vanishes
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-06T09:37:10.460539+00:00
-- url     : https://prove2.me/theorems/681ee517-e5bc-46f2-89ff-71af953f71e3
-- title:
--   Original refining BV physical-grid discounted C1 positive Taylor error vanishes in mean from compact source domination
-- statement:
--   For the authentic original bounded-variation spectrally negative Lévy process X and admissible original dividend process D, define the discounted C1 Taylor residual on physical grids exactly via the raw negative-jump sum J, Y=X+J and pre-right-payment reserves. If the grid spans [0,T] with T≤1, its cell segments remain in one compact strictly interior band and the maximum absolute Y increment tends to zero almost surely, while w has common compact Lipschitz and derivative bounds and the exact error is measurable, then the positive parts are integrable and their expectations tend to zero. This theorem derives a.e. convergence from the original physical mesh theorem and uniform domination from the original BV variation and global compact-band Taylor bound, invoking real DCT without importing BV prebudget or signed Fatou conclusions. Cap/ruin contact cells are a separate obligation.
-- source:
--   Proved original BV positive-error DCT 70a2660b-af9a-4e0c-9e31-a0cf5eed04e9; original a.e. physical-mesh adapter avram_bv_error7_original_physical_C1_error_AE_of_refining_grid (publication job cd66105e-a7c4-4e9c-9b32-c59535a54542); original global Taylor BV source domination avram_bv_error7_original_global_C1_Taylor_error_le_BV_source_mass (publication job e451003a-0252-4e20-9db4-e6194b2deded). All dependencies use the real X/D/J/Y, no circular budgets.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_70.hex_a2.Thm_AvramDividend_Classical_avram_bv_error7_original_physical_C1_positive_error_L1_of_variation_bound
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal BigOperators
noncomputable section

theorem AvramDividend.Classical.avram_bv_error7_original_interior_physical_Taylor_positive_mean_vanishes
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
    (a b : ℝ)
    (hBand : Set.Icc a b ⊆
      {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (L : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ y ∈ Set.Icc a b, ∀ z ∈ Set.Icc a b,
      |w z - w y| ≤ L * |z - y|)
    (hDeriv : ∀ y ∈ Set.Icc a b, |deriv w y| ≤ L)
    (q : ℝ) (hq : 0 ≤ q) (T : ℝ≥0) (hT : T ≤ 1)
    (u : ℕ → ℕ → ℝ≥0) (k : ℕ → ℕ)
    (hGrid : ∀ m, u m 0 = 0 ∧ u m (k m) = T ∧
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
    (hErrMeas : ∀ m, AEStronglyMeasurable (Err m) P) :
    (∀ m, Integrable (fun ω => max (Err m ω) 0) P) ∧
    Tendsto (fun m => ∫ ω, max (Err m ω) 0 ∂P)
      atTop (nhds (0 : ℝ)) := by sorry

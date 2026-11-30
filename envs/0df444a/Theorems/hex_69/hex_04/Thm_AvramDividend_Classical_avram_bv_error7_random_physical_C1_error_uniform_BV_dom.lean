-- Prove2me | Theorems.hex_69.hex_04.Thm_AvramDividend_Classical_avram_bv_error7_random_physical_C1_error_uniform_BV_dom
-- name    : AvramDividend.Classical.avram_bv_error7_random_physical_C1_error_uniform_BV_dom
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-06T12:16:24.050744+00:00
-- url     : https://prove2.me/theorems/6904c858-45f0-4e76-a673-b05e005217ec
-- title:
--   Original BV sample-dependent stopped physical-grid C1 error has one uniform L1 source envelope
-- statement:
--   For the actual original BV spectrally negative Levy X and admissible dividend D, allow physical grid endpoints and cell count to depend on sample omega at each refinement index. On one almost-sure set, if all cells are contained in a common compact positive-subcap band and w admits its genuine compact Lipschitz/derivative envelope, every original discounted Taylor residual is bounded in norm by the same integrable original source mass 2L (|drift|T + |T drift - X_T|). This uniform-in-all-grids a.e. control permits random grids without intersecting uncountably many exceptional events; neither mesh size nor signed BV prebudget is used.
-- source:
--   Original all-grid pathwise BV dominance 12895109-9e0a-455c-b5af-3e5a94510b3b is already Proved. This theorem instantiates its grid universal quantifier with u_m(omega) after fixing an a.e. BV path. It is a distinct genuine sample-dependent-grid bridge to the stochastic DCT.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal BigOperators
noncomputable section

theorem AvramDividend.Classical.avram_bv_error7_random_physical_C1_error_uniform_BV_dom
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hBV : X.BoundedVariation)
    (x : ℝ) (C : ℝ≥0∞)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (w : ℝ → ℝ) (a b L : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ y ∈ Set.Icc a b, ∀ z ∈ Set.Icc a b,
      |w z - w y| ≤ L * |z - y|)
    (hDeriv : ∀ y ∈ Set.Icc a b, |deriv w y| ≤ L)
    (q : ℝ) (hq : 0 ≤ q) (T : ℝ≥0)
    (u : ℕ → Ω → ℕ → ℝ≥0) (k : ℕ → Ω → ℕ)
    (hGrid : ∀ m ω, u m ω 0 = 0 ∧ u m ω (k m ω) = T ∧
      (∀ i, i < k m ω → u m ω i ≤ u m ω (i + 1)))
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
    (hCells : ∀ᵐ ω ∂P,
      (let J : ℝ≥0 → ℝ := fun t =>
        ∑' v : ℝ≥0, if 0 < v ∧ v ≤ t then
          Function.leftLim (fun r : ℝ≥0 => X.X r ω) v - X.X v ω
        else 0
       let Y : ℝ≥0 → ℝ := fun t => X.X t ω + J t
       let z : ℕ → ℕ → ℝ := fun m i =>
         x + X.X (u m ω i) ω - rightLimit D (u m ω i) ω
       let c : ℕ → ℕ → ℝ := fun m i =>
         Y (u m ω (i + 1)) - Y (u m ω i)
       ∀ m i, i < k m ω →
         Set.uIcc (z m i) (z m i + c m i) ⊆ Set.Icc a b)) :
    ∀ᵐ ω ∂P, ∀ m,
      ‖Err m ω‖ ≤ (2 * L) * (|X.drift| * (T : ℝ) +
        |(T : ℝ) * X.drift - X.X T ω|) := by sorry

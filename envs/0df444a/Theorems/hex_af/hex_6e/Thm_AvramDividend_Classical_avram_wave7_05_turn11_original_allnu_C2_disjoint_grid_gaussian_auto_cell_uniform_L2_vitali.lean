-- Prove2me | Theorems.hex_af.hex_6e.Thm_AvramDividend_Classical_avram_wave7_05_turn11_original_allnu_C2_disjoint_grid_gaussian_auto_cell_uniform_L2_vitali
-- name    : AvramDividend.Classical.avram_wave7_05_turn11_original_allnu_C2_disjoint_grid_gaussian_auto_cell_uniform_L2_vitali
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-03T11:12:52.922826+00:00
-- url     : https://prove2.me/theorems/af6e5592-3fa0-4eaf-ab49-009b3183e21b
-- title:
--   Original stopped C2 Gaussian grid uniform L2 Vitali cap with automatic source cells
-- statement:
--   For the original spectrally negative Levy process under explicit same-space Gaussian residual decomposition, source stoppedValue identity at deterministic starts, a deterministic gradient cap K, pairwise disjoint grid intervals and total grid length at most T, the actual stopped Gaussian gradient finite grid has extended L2 norm at most the square root of T sigma squared K squared. Uses the automatically derived source cell second-moment bound and the accepted L2 seminorm bridge; no per-cell L2 or energy hypothesis is required.
-- source:
--   Original automatic-cell stopped source Gaussian finite-grid L2 bound and accepted square moment to L2 seminorm bridge.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_3d.hex_4a.Thm_AvramDividend_Classical_avram_wave7_05_turn11_original_allnu_C2_disjoint_grid_gaussian_auto_cell_total_L2
import Theorems.hex_e8.hex_ac.Thm_AvramDividend_Classical_avram_wave7_05_turn11_gaussian_grid_L2_of_second_moment_bound

open MeasureTheory ProbabilityTheory Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

/-! Uniform finite-grid L² control for the actual stopped original-process gradient. -/

theorem AvramDividend.Classical.avram_wave7_05_turn11_original_allnu_C2_disjoint_grid_gaussian_auto_cell_uniform_L2_vitali
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (Y : SpectrallyNegativeLevy P 𝓕)
    (hYν : Y.ν = 0) (hYσ : Y.σ = X.σ)
    (Jsmall Jlarge : ℝ≥0 → Ω → ℝ)
    (hSourceDecomp : ∀ (u : ℝ≥0) (ω : Ω),
      X.X u ω = (u : ℝ) * X.c +
        (Y.X u ω - (u : ℝ) * Y.c) + Jsmall u ω + Jlarge u ω)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (w : ℝ → ℝ) (C : ℝ≥0∞)
    (hw : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (q : ℝ) (T : ℝ≥0)
    (S : Finset ℕ) (s t : ℕ → ℝ≥0)
    (hst : ∀ i ∈ S, s i ≤ t i)
    (hSep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      t i ≤ s j ∨ t j ≤ s i)
    (hTotal : (∑ i ∈ S, ((t i - s i) : ℝ≥0) : ℝ) ≤ (T : ℝ))
    (K : ℝ) (hK : 0 ≤ K)
    (hGsource : ∀ i ∈ S,
      (fun ω => if s i ≤ T then
        (Real.exp (-(q * (s i : ℝ))) *
          deriv w (Function.leftLim
            (fun u : ℝ≥0 => x + X.X u ω - rightLimit D u ω) (s i))) *
        (if (s i : ℝ≥0∞) ≤ ruinTime X x D ω then (1 : ℝ) else 0)
      else 0) = stoppedValue (fun u ω =>
        if u ≤ T then
          (Real.exp (-(q * (u : ℝ))) *
            deriv w (Function.leftLim
              (fun v : ℝ≥0 => x + X.X v ω - rightLimit D v ω) u)) *
          (if (u : ℝ≥0∞) ≤ ruinTime X x D ω then (1 : ℝ) else 0)
        else 0) (fun _ : Ω => (s i : WithTop ℝ≥0)))
    (hGbound : ∀ i ∈ S, ∀ ω,
      |if s i ≤ T then
        (Real.exp (-(q * (s i : ℝ))) *
          deriv w (Function.leftLim
            (fun u : ℝ≥0 => x + X.X u ω - rightLimit D u ω) (s i))) *
        (if (s i : ℝ≥0∞) ≤ ruinTime X x D ω then (1 : ℝ) else 0)
      else 0| ≤ K) :
    let G : ℕ → Ω → ℝ := fun i ω =>
      if s i ≤ T then
        (Real.exp (-(q * (s i : ℝ))) *
          deriv w (Function.leftLim
            (fun u : ℝ≥0 => x + X.X u ω - rightLimit D u ω) (s i))) *
        (if (s i : ℝ≥0∞) ≤ ruinTime X x D ω then (1 : ℝ) else 0)
      else 0
    let F : ℕ → Ω → ℝ := fun i ω =>
      G i ω * (Y.X (t i) ω - Y.X (s i) ω -
        ((t i - s i) : ℝ) * Y.c)
    eLpNorm (fun ω => ∑ i ∈ S, F i ω) (2 : ℝ≥0∞) P ≤
      ENNReal.ofReal (Real.sqrt ((T : ℝ) * X.σ ^ 2 * K ^ 2)) := by sorry

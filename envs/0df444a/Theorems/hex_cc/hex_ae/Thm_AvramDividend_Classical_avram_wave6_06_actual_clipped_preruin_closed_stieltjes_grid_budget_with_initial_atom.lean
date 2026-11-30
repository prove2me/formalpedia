-- Prove2me | Theorems.hex_cc.hex_ae.Thm_AvramDividend_Classical_avram_wave6_06_actual_clipped_preruin_closed_stieltjes_grid_budget_with_initial_atom
-- name    : AvramDividend.Classical.avram_wave6_06_actual_clipped_preruin_closed_stieltjes_grid_budget_with_initial_atom
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-02T09:46:14.862049+00:00
-- url     : https://prove2.me/theorems/ccaee0e7-2579-42f8-a646-fe31f6dd2134
-- title:
--   Actual clipped pre-ruin complete closed Stieltjes cash budget including the time-zero dividend atom
-- statement:
--   For the original Levy X, left-continuous admissible dividend D, and τ-clipped pre-ruin source grids covering the random stop, obtain a complete [0,τ] discounted Stieltjes cash bound by the exact initial right-dividend atom D_{0+}, all chronological original source-frozen pre/postpayment value drops, and a single q·mesh·whole-source-mass error that vanishes. No time-zero atom, diffuse/singular-continuous Stieltjes mass or simultaneous Levy/dividend atom is dropped. This is the closed-horizon dividend-leg interface; it does not assert the missing mixed Gaussian+jump source Ito–Meyer identity or identify the positive ruin boundary.
-- source:
--   Avram Proposition 4(i), genuine source discounted dividends. Proved Chat06 29a2b4cf clipped (0,τ] entire Stieltjes budget plus Proved 28fa6c0e exact Icc zero-atom decomposition.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_29.hex_a2.Thm_AvramDividend_Classical_avram_wave6_06_actual_clipped_preruin_full_stieltjes_grid_budget_and_vanishing_mass_error
import Theorems.hex_28.hex_fa.Thm_AvramDividend_Classical_avram_wave4_03_dividendMeasure_Icc_weighted_zeroAtom_plus_Ioc
open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal BigOperators
noncomputable section

theorem AvramDividend.Classical.avram_wave6_06_actual_clipped_preruin_closed_stieltjes_grid_budget_with_initial_atom
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (q : ℝ) (hq : 0 ≤ q) (w V : ℝ → ℝ)
    (hw_cont : ContinuousOn w (Ici 0))
    (hw_smooth : ContDiffOn ℝ 1 w {z : ℝ | 0 < z ∧ ENNReal.ofReal z < C})
    (hw_grad : ∀ z : ℝ, 0 < z → ENNReal.ofReal z < C → 1 ≤ deriv w z)
    (hVtop : C = ⊤ → ∀ z : ℝ, V z = w z)
    (hVfinite : C ≠ ⊤ → ∀ z : ℝ,
      V z = if z ≤ C.toReal then w z else w C.toReal + (z - C.toReal))
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (ω : Ω) (τ : Ω → ℝ≥0) (T : ℝ≥0)
    (hτT : τ ω ≤ T)
    (hPre : τ ω = 0 ∨ (τ ω : ℝ≥0∞) < ruinTime X x D ω)
    (u : ℕ → ℕ → ℝ≥0) (hu : ∀ n, Monotone (u n))
    (k : ℕ → ℕ) (hzero : ∀ n, u n 0 = 0)
    (hcover : ∀ n, τ ω ≤ u n (k n))
    (mesh : ℕ → ℝ) (hm : ∀ n, 0 ≤ mesh n)
    (hmesh : ∀ n i, i < k n →
      ((u n (i + 1) : ℝ) - (u n i : ℝ)) ≤ mesh n)
    (hmesh0 : Tendsto mesh atTop (𝓝 0)) :
    (let v : ℕ → ℕ → ℝ≥0 := fun n i => min (u n i) (τ ω)
     (∀ n,
      (∫⁻ s in Icc (0 : ℝ) (τ ω : ℝ),
        ENNReal.ofReal (Real.exp (-(q * s))) ∂(dividendMeasure D ω)) ≤
      ENNReal.ofReal (rightLimit D 0 ω) * ENNReal.ofReal (Real.exp (-(q * 0))) +
      ((∑ i ∈ Finset.range (k n),
        ENNReal.ofReal (Real.exp (-(q * (v n (i + 1) : ℝ)))) *
          ENNReal.ofReal
            (V (x + X.X (v n (i + 1)) ω - rightLimit D (v n i) ω) -
             V (x + X.X (v n (i + 1)) ω - rightLimit D (v n (i + 1)) ω))) +
        ENNReal.ofReal (q * mesh n) *
          dividendMeasure D ω (Ioc (0 : ℝ) (τ ω : ℝ)))) ∧
     Tendsto
       (fun n =>
         (ENNReal.ofReal (q * mesh n) *
          dividendMeasure D ω (Ioc (0 : ℝ) (τ ω : ℝ))).toReal)
       atTop (𝓝 0)) := by sorry

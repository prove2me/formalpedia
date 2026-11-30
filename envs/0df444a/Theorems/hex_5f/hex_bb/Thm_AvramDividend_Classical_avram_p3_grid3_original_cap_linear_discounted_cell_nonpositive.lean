-- Prove2me | Theorems.hex_5f.hex_bb.Thm_AvramDividend_Classical_avram_p3_grid3_original_cap_linear_discounted_cell_nonpositive
-- name    : AvramDividend.Classical.avram_p3_grid3_original_cap_linear_discounted_cell_nonpositive
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-05T17:58:14.506624+00:00
-- url     : https://prove2.me/theorems/5fbbdf00-e849-4064-b677-fe9370773030
-- title:
--   Original BV cap-linear discounted Stieltjes dividend-cell sign through positive-cap contact
-- statement:
--   For the canonical cap-linear extension V of the original BV candidate w, every strict pre-ruin original-process dividend cell has a nonpositive exact discounted cash-plus-increment contribution, including finite positive cap contact. This removes the abstract V extension interface using only the original X, actual D and existing strict pre-ruin hypothesis, without frozen-drift cap margin.

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_7c.hex_38.Thm_AvramDividend_Classical_avram_p3_c_bvchain_public_original_anycap_discounted_cell_nonpos
open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_p3_grid3_original_cap_linear_discounted_cell_nonpositive
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (w : ℝ → ℝ) (hw_cont : ContinuousOn w (Ici 0))
    (hw_smooth : ContDiffOn ℝ 1 w
      {z : ℝ | 0 < z ∧ ENNReal.ofReal z < C})
    (hw_grad : ∀ z : ℝ, 0 < z →
      ENNReal.ofReal z < C → 1 ≤ deriv w z)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (ω : Ω) (q : ℝ) (hq : 0 ≤ q)
    (a b : ℝ≥0) (hab : a ≤ b)
    (hPre : b = 0 ∨ (b : ℝ≥0∞) < ruinTime X x D ω) :
    let V : ℝ → ℝ := fun z =>
      if C = ⊤ then w z
      else if z ≤ C.toReal then w z else w C.toReal + (z - C.toReal)
    (∫⁻ t in Ioc (a : ℝ) (b : ℝ),
      ENNReal.ofReal (Real.exp (-(q * t)))
        ∂(dividendMeasure D ω)).toReal +
      Real.exp (-(q * (a : ℝ))) *
        (V (x + X.X b ω - rightLimit D b ω) -
          V (x + X.X b ω - rightLimit D a ω)) ≤ 0 := by sorry

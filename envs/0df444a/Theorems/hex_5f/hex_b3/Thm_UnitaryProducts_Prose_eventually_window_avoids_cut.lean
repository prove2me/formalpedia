-- Prove2me | Theorems.hex_5f.hex_b3.Thm_UnitaryProducts_Prose_eventually_window_avoids_cut
-- name    : UnitaryProducts.Prose.eventually_window_avoids_cut
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:31:38.330103+00:00
-- url     : https://prove2.me/theorems/5fb3c1cc-6d07-59d8-a0aa-13b1819966cf
-- title:
--   Prose: eventually window avoids cut
-- statement:
--   Section 4, freezing the center: half the omitted-arc length as margin puts every phase
--   in the principal turn, whose exponential avoids the logarithmic cut.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L280-L288
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L280-L288

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose

theorem UnitaryProducts.Prose.eventually_window_avoids_cut {a : ℝ → ℝ} {s₀ θ : ℝ} {S : Set ℝ}
    (ha : ContinuousWithinAt a S s₀) (hθ : 0 < θ) :
    ∀ᶠ s in 𝓝[S] s₀, |a s - a s₀| < θ / 2 ∧
      ∀ x ∈ Icc (a s) (a s + (2 * π - θ)),
        x - (a s₀ + (2 * π - θ) / 2) ∈ Ioo (-π) π ∧
        Complex.exp (-I * ((x - (a s₀ + (2 * π - θ) / 2) : ℝ) : ℂ)) ∈
          Complex.slitPlane := by sorry

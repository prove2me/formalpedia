-- Prove2me | Theorems.hex_84.hex_d0.Thm_UnitaryProducts_Prose_exists_uniform_walkLogResolvent_bound
-- name    : UnitaryProducts.Prose.exists_uniform_walkLogResolvent_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:31:52.269421+00:00
-- url     : https://prove2.me/theorems/84d0d214-421a-5881-8fdb-d60f329ed979
-- title:
--   Prose: exists uniform walk Log Resolvent bound
-- statement:
--   Section 4, immediately after the logarithm integral: freezing the center of the
--   walk's moving spectral window gives a resolvent bound uniform in `s` and `u`, on a
--   closed relative neighborhood (including endpoints of the walk).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L441-L507
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L441-L507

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
attribute [local instance] matrixCStarAlgebra
open UnitaryProducts.Paper
open scoped Pointwise
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.exists_uniform_walkLogResolvent_bound (a : ℝ → ℝ) (w : ℝ) (W : ℝ → 𝕄)
    (hw : w < 2 * π) (ha : ContinuousOn a (Icc (0 : ℝ) 1))
    (hW : ContinuousOn W (Icc (0 : ℝ) 1)) (hunit : (walk W 1).1)
    (harc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ spectrum ℂ (W s),
      ∃ x ∈ Icc (a s) (a s + w), z = Complex.exp (-I * (x : ℂ)))
    {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) :
    ∃ δ > 0, ∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, |s - s₀| ≤ δ →
      spectrum ℂ (Complex.exp (I * ((a s₀ + w / 2 : ℝ) : ℂ)) • W s) ⊆
        Complex.slitPlane ∧
      ∀ u ∈ Icc (0 : ℝ) 1,
        ‖walkLogResolvent (Complex.exp (I * ((a s₀ + w / 2 : ℝ) : ℂ)) • W s) u‖ ≤ C := by sorry

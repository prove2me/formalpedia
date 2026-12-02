-- Prove2me | Theorems.hex_b5.hex_2a.Thm_UnitaryProducts_Prose_spectral_extrema_straddle_cut
-- name    : UnitaryProducts.Prose.spectral_extrema_straddle_cut
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:31:59.99699+00:00
-- url     : https://prove2.me/theorems/b52a19d3-b91b-55e2-b293-95b0da130732
-- title:
--   Prose: spectral extrema straddle cut
-- statement:
--   Section 4, transfer paragraph: nonempty band and complementary arc imply
--   `l < β < r`, for the logarithm whose spectrum lies in the open turn.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L592-L610
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L592-L610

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
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.spectral_extrema_straddle_cut {A U : 𝕄} (hA : A.IsHermitian) {α β : ℝ}
    (hU : spectrum ℂ U = (fun θ : ℝ ↦ Complex.exp (-I * (θ : ℂ))) '' spectrum ℝ A)
    (hopen : ∀ x ∈ spectrum ℝ A, x ∈ Ioo α (α + 2 * π)) (hβ : β < α + 2 * π)
    (hband : ∃ θ ∈ Ioo α β, Complex.exp (-I * (θ : ℂ)) ∈ spectrum ℂ U)
    (hcomp : ∃ θ ∈ Ioo β (α + 2 * π),
      Complex.exp (-I * (θ : ℂ)) ∈ spectrum ℂ U) :
    spectralBottom A < β ∧ β < -spectralBottom (-A) := by sorry

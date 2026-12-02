-- Prove2me | Theorems.hex_cb.hex_10.Thm_UnitaryProducts_Prose_existsUnique_log_open_turn
-- name    : UnitaryProducts.Prose.existsUnique_log_open_turn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:31:59.300225+00:00
-- url     : https://prove2.me/theorems/cb10acd4-eae2-514a-838d-9c4f74068e26
-- title:
--   Prose: exists Unique log open turn
-- statement:
--   Section 4, a nonspectral lower endpoint determines exactly one Hermitian logarithm
--   with spectrum in the open turn.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L577-L587
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L577-L587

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

theorem UnitaryProducts.Prose.existsUnique_log_open_turn (W : unitary 𝕄) (α : ℝ)
    (hcut : Complex.exp (-I * (α : ℂ)) ∉ spectrum ℂ (W : 𝕄)) :
    ∃! H : 𝕄, ∃ hH : H.IsHermitian,
      (∀ i, hH.eigenvalues i ∈ Ioo α (α + 2 * π)) ∧ evol H 1 = (W : 𝕄) := by sorry

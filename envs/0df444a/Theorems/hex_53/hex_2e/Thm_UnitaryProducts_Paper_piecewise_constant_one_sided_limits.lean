-- Prove2me | Theorems.hex_53.hex_2e.Thm_UnitaryProducts_Paper_piecewise_constant_one_sided_limits
-- name    : UnitaryProducts.Paper.piecewise_constant_one_sided_limits
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:54:22.453518+00:00
-- url     : https://prove2.me/theorems/532ecb11-526b-51dd-8023-4e6ad3f14a97
-- title:
--   Paper: piecewise constant one sided limits
-- statement:
--   Section 1, regulated matrix families: finite piecewise-constant families have both one-sided
--   limits at the appropriate points. Node values remain unrestricted and can be sampled.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Introduction.lean#L76-L80
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Introduction.lean#L76-L80

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Definitions.hex_5b.hex_25.Def_UnitaryProducts_Evolution_RegulatedComparison
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_86.hex_f2.Def_UnitaryProducts_Spectral_WidthAndGap
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Real Set Filter MeasureTheory Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.piecewise_constant_one_sided_limits (H : ℝ → 𝕄) (a : ℕ → ℝ) (G : ℕ → 𝕄)
    (n : ℕ) (hc : ∀ j < n, ∀ x ∈ Ioo (a j) (a (j + 1)), H x = G j) :
    (∀ t ∈ Ico (a 0) (a n), ∃ L, Tendsto H (𝓝[>] t) (𝓝 L)) ∧
      (∀ t ∈ Ioc (a 0) (a n), ∃ L, Tendsto H (𝓝[<] t) (𝓝 L)) := by sorry

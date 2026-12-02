-- Prove2me | Theorems.hex_a0.hex_59.Thm_UnitaryProducts_Paper_midpoint_error_of_odd
-- name    : UnitaryProducts.Paper.midpoint_error_of_odd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:28:02.666635+00:00
-- url     : https://prove2.me/theorems/a059c9ea-701a-5a7f-9209-4c99eac916dd
-- title:
--   Paper: midpoint error of odd
-- statement:
--   Section 1, the bound for any odd entry function: local finiteness, monotonicity and even the
--   step-function condition are unnecessary for a fixed finite midpoint product.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Introduction.lean#L162-L200
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Introduction.lean#L162-L200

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

theorem UnitaryProducts.Paper.midpoint_error_of_odd {H U : ℝ → 𝕄} {T : ℝ} (hT : 0 < T)
    (hreg : IsRegulated H 0 T) (hH : ∀ t ∈ Icc 0 T, (H t).IsHermitian)
    (hU : IsEvolution H U 0 T) (F : ℝ → ℝ) (hodd : ∀ x, F (-x) = -F x)
    (n : ℕ) (t : ℕ → ℝ) (ht : (variationCheckpoints H T n).2.1 t) :
    ‖midpointProduct ((levelFunctionData F).2 H) n t - U T‖ ≤
      (∑ j ∈ Finset.range n, ∫ x in t j..t (j + 1),
        ‖H x - H ((t j + t (j + 1)) / 2)‖) +
      T * ⨆ j : Fin n, ‖H ((t j + t (j + 1)) / 2) -
        (levelFunctionData F).1 (H ((t j + t (j + 1)) / 2))‖ := by sorry

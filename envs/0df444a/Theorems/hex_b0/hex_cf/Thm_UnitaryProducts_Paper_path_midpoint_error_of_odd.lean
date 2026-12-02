-- Prove2me | Theorems.hex_b0.hex_cf.Thm_UnitaryProducts_Paper_path_midpoint_error_of_odd
-- name    : UnitaryProducts.Paper.path_midpoint_error_of_odd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:54:37.718678+00:00
-- url     : https://prove2.me/theorems/b0cf7c18-ba08-5f7e-b05d-43208a8b00f3
-- title:
--   Paper: path midpoint error of odd
-- statement:
--   Section 1, the midpoint bound for any odd entry function, in the paper's path/time notation.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Introduction.lean#L203-L223
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Introduction.lean#L203-L223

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

theorem UnitaryProducts.Paper.path_midpoint_error_of_odd {H U : ℝ → 𝕄} {T : ℝ} (hT : 0 < T)
    (hreg : IsRegulated H 0 1) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T)
    (F : ℝ → ℝ) (hodd : ∀ x, F (-x) = -F x)
    (n : ℕ) (s : ℕ → ℝ) (hs : (variationCheckpoints H 1 n).2.1 s) :
    ‖midpointProductOver ((levelFunctionData F).2 H) T n s - U T‖ ≤
      T * ((∑ j ∈ Finset.range n, ∫ x in s j..s (j + 1),
        ‖H x - H ((s j + s (j + 1)) / 2)‖) +
      ⨆ j : Fin n, ‖H ((s j + s (j + 1)) / 2) -
        (levelFunctionData F).1 (H ((s j + s (j + 1)) / 2))‖) := by sorry

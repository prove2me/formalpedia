-- Prove2me | Theorems.hex_60.hex_5e.Thm_UnitaryProducts_Paper_sampled_entry_map_finite_image
-- name    : UnitaryProducts.Paper.sampled_entry_map_finite_image
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:28:05.435211+00:00
-- url     : https://prove2.me/theorems/605ed67c-17a9-516a-8c00-a9dc564e806c
-- title:
--   Paper: sampled entry map finite image
-- statement:
--   Section 1, finite entry data: finitely many samples,
--   with any entry map, supply finitely many held values. Bit precision for the midpoint path is
--   additionally certified by `midpoint_bit_truncation_finite_precision`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Introduction.lean#L296-L300
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Introduction.lean#L296-L300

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

theorem UnitaryProducts.Paper.sampled_entry_map_finite_image (H : ℝ → 𝕄) (F : ℝ → ℝ) (n : ℕ)
    (s : Fin n → ℝ) (index : ℝ → Fin n) :
    Set.Finite (Set.range (fun t ↦ scalarEntryMap F (H (s (index t))))) := by sorry

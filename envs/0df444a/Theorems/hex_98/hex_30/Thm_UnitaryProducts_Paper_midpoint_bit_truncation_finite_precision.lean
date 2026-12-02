-- Prove2me | Theorems.hex_98.hex_30.Thm_UnitaryProducts_Paper_midpoint_bit_truncation_finite_precision
-- name    : UnitaryProducts.Paper.midpoint_bit_truncation_finite_precision
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:54:55.308878+00:00
-- url     : https://prove2.me/theorems/98305aa0-aae2-5591-9e1e-6b08b15aedee
-- title:
--   Paper: midpoint bit truncation finite precision
-- statement:
--   Section 1, finite entry data: the truncated midpoint path
--   uses finitely many samples, and every real and imaginary entry is an integer divided by `2 ^ k`.
--   Here `index` selects a held interval; the conclusion holds for every selection, including any
--   choice at checkpoint boundaries. No regularity or Hermitian hypothesis is needed.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Introduction.lean#L306-L316
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Introduction.lean#L306-L316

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

theorem UnitaryProducts.Paper.midpoint_bit_truncation_finite_precision (H : ℝ → 𝕄) (k n : ℕ)
    (s : ℕ → ℝ) (index : ℝ → Fin n) :
    let G := fun t ↦ truncHerm k (H ((s (index t) + s ((index t : ℕ) + 1)) / 2))
    Set.Finite (Set.range G) ∧
      ∀ t p q, ∃ a b : ℤ, (G t p q).re = (a : ℝ) / 2 ^ k ∧
        (G t p q).im = (b : ℝ) / 2 ^ k := by sorry

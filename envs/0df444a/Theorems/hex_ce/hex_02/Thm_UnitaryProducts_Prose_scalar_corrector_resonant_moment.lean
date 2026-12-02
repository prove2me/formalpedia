-- Prove2me | Theorems.hex_ce.hex_02.Thm_UnitaryProducts_Prose_scalar_corrector_resonant_moment
-- name    : UnitaryProducts.Prose.scalar_corrector_resonant_moment
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:11:04.091993+00:00
-- url     : https://prove2.me/theorems/ce02491c-3c2f-591d-a8ed-833aaf75bd5a
-- title:
--   Prose: scalar corrector resonant moment
-- statement:
--   At a nonzero integer resonance the exponential moment is
--   `-i (-1)^m / x`, exactly the obstruction displayed in Section 4.1.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ExactCorrection.lean#L105-L128
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ExactCorrection.lean#L105-L128

module
public import Definitions.hex_e8.hex_86.Def_UnitaryProducts_Evolution_DuhamelIntegral
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Definitions.hex_1b.hex_ba.Def_UnitaryProducts_Prose_ExactCorrection
set_option autoImplicit true
@[expose] public section
public section
open Complex Real Set MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.scalar_corrector_resonant_moment {m : ℤ} (hm : m ≠ 0) :
    (∫ t in (-1 / 2 : ℝ)..(1 / 2),
      (t : ℂ) * Complex.exp (I * (2 * π * m : ℝ) * (t : ℂ))) =
      -I * (-1 : ℂ)^m / (2 * π * m : ℝ) := by sorry

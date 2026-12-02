-- Prove2me | Theorems.hex_8a.hex_ea.Thm_UnitaryProducts_Prose_scalar_corrector_centered_moment
-- name    : UnitaryProducts.Prose.scalar_corrector_centered_moment
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:09:01.556977+00:00
-- url     : https://prove2.me/theorems/8aea3774-f25c-5d8f-96da-af2c13064938
-- title:
--   Prose: scalar corrector centered moment
-- statement:
--   The scalar first moment on the centered cell, evaluated by its primitive.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ExactCorrection.lean#L40-L59
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ExactCorrection.lean#L40-L59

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

theorem UnitaryProducts.Prose.scalar_corrector_centered_moment {x : ℝ} (hx : x ≠ 0) :
    (∫ t in (-1 / 2 : ℝ)..(1 / 2), (t : ℂ) * Complex.exp (I * x * (t : ℂ))) =
      Complex.exp (I * x / 2) * ((1 / 2 : ℂ) / (I * x) + 1 / (x : ℂ)^2) -
      Complex.exp (-(I * x / 2)) * ((-1 / 2 : ℂ) / (I * x) + 1 / (x : ℂ)^2) := by sorry

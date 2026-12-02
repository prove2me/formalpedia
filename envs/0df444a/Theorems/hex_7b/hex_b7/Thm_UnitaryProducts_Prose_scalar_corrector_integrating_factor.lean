-- Prove2me | Theorems.hex_7b.hex_b7.Thm_UnitaryProducts_Prose_scalar_corrector_integrating_factor
-- name    : UnitaryProducts.Prose.scalar_corrector_integrating_factor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:09:01.366205+00:00
-- url     : https://prove2.me/theorems/7bb71d7d-ca37-550d-975b-f01d17355ad7
-- title:
--   Prose: scalar corrector integrating factor
-- statement:
--   Section 4.1: multiplying the entry equation by its integrating factor.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ExactCorrection.lean#L32-L37
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ExactCorrection.lean#L32-L37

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

theorem UnitaryProducts.Prose.scalar_corrector_integrating_factor {x : ℝ} {a : ℂ} {y : ℝ → ℂ} {t : ℝ}
    (hy : HasDerivAt y ((t : ℂ) * a - I * x * y t) t) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (I * x * (s : ℂ)) * y s)
      ((t : ℂ) * Complex.exp (I * x * (t : ℂ)) * a) t := by sorry

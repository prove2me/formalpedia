-- Prove2me | Theorems.hex_69.hex_a8.Thm_UnitaryProducts_norm_evol_mul_mul_evol
-- name    : UnitaryProducts.norm_evol_mul_mul_evol
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:08:59.543243+00:00
-- url     : https://prove2.me/theorems/69a8b017-1bcd-5616-9e72-affcf78f3b22
-- title:
--   Unitary Products: norm evol mul mul evol
-- statement:
--   Multiplying by unitaries `e^{-iuA}`, `e^{-ivB}` on the two sides preserves the norm.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RoundedTransfer.lean#L48-L51
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RoundedTransfer.lean#L48-L51

module
public import Definitions.hex_39.hex_80.Def_UnitaryProducts_Comparison_UnitStepPathDAT
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_cb.hex_8e.Def_UnitaryProducts_Evolution_RoundedTransfer
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Set Real UnitaryProducts.Corrector MeasureTheory Complex
open UnitaryProducts
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.norm_evol_mul_mul_evol {A B : 𝕄} (hA : A.IsHermitian) (hB : B.IsHermitian) (X : 𝕄)
    (u v : ℝ) : ‖evol A u * X * evol B v‖ = ‖X‖ := by sorry

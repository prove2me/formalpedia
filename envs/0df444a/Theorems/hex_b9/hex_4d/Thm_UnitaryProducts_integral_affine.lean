-- Prove2me | Theorems.hex_b9.hex_4d.Thm_UnitaryProducts_integral_affine
-- name    : UnitaryProducts.integral_affine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:06:11.225163+00:00
-- url     : https://prove2.me/theorems/b94d2e95-91a5-5e59-a6eb-8f53d6a3f1f0
-- title:
--   Unitary Products: integral affine
-- statement:
--   The integral of an affine function from its zero of reference.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/IntegratedComparison.lean#L26-L33
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/IntegratedComparison.lean#L26-L33

module
public import Definitions.hex_e1.hex_cc.Def_UnitaryProducts_Corrector_CommutatorRegularity
public import Definitions.hex_52.hex_56.Def_UnitaryProducts_Corrector_IntegratedComparison
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Set UnitaryProducts.Corrector Real Complex MeasureTheory

theorem UnitaryProducts.integral_affine (a t p q : ℝ) :
    (∫ s in a..t, (p * (s - a) + q)) = p * (t - a) ^ 2 / 2 + q * (t - a) := by sorry

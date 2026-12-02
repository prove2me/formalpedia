-- Prove2me | Theorems.hex_8c.hex_6a.Thm_UnitaryProducts_exp_neg_I_mul_argBranch
-- name    : UnitaryProducts.exp_neg_I_mul_argBranch
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:04:41.870638+00:00
-- url     : https://prove2.me/theorems/8c6aaa5f-74d6-5b69-a056-c18491089bbe
-- title:
--   Unitary Products: exp neg I mul arg Branch
-- statement:
--   The branch inverts `z ↦ e^{-iz}` on the unit circle.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmBranch.lean#L105-L119
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmBranch.lean#L105-L119

module
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set Real UnitaryProducts.Corrector
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.exp_neg_I_mul_argBranch {α : ℝ} {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp (-I * argBranch α z) = z := by sorry

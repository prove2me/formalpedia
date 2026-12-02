-- Prove2me | Theorems.hex_65.hex_66.Thm_UnitaryProducts_exp_mul_I_mem_argDomain
-- name    : UnitaryProducts.exp_mul_I_mem_argDomain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:04:40.366598+00:00
-- url     : https://prove2.me/theorems/65666707-16f2-56a3-b0d5-ca89ffd9fced
-- title:
--   Unitary Products: exp mul I mem arg Domain
-- statement:
--   $e^{i\theta}$ lies in `argDomain α` when $|\theta - \alpha| < \pi$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmBranch.lean#L87-L92
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmBranch.lean#L87-L92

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

theorem UnitaryProducts.exp_mul_I_mem_argDomain {α θ : ℝ} (h : |θ - α| < π) :
    Complex.exp ((θ : ℂ) * I) ∈ argDomain α := by sorry

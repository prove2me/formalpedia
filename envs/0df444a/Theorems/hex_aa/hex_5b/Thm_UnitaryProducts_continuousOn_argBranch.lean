-- Prove2me | Theorems.hex_aa.hex_5b.Thm_UnitaryProducts_continuousOn_argBranch
-- name    : UnitaryProducts.continuousOn_argBranch
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:04:41.509845+00:00
-- url     : https://prove2.me/theorems/aa5b0c17-1344-506c-9438-728e24a75507
-- title:
--   Unitary Products: continuous On arg Branch
-- statement:
--   `argBranch α` is continuous off its slit.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmBranch.lean#L65-L73
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmBranch.lean#L65-L73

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

theorem UnitaryProducts.continuousOn_argBranch (α : ℝ) : ContinuousOn (argBranch α) (argDomain α) := by sorry

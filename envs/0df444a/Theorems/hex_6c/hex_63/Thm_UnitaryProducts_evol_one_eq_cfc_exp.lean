-- Prove2me | Theorems.hex_6c.hex_63.Thm_UnitaryProducts_evol_one_eq_cfc_exp
-- name    : UnitaryProducts.evol_one_eq_cfc_exp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:04:41.591075+00:00
-- url     : https://prove2.me/theorems/6c6357b2-943d-5b03-87df-5b7ec4e6529b
-- title:
--   Unitary Products: evol one eq cfc exp
-- statement:
--   $e^{-iH}$ is the functional calculus of $z \mapsto e^{-iz}$ at a Hermitian $H$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmBranch.lean#L163-L167
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmBranch.lean#L163-L167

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

theorem UnitaryProducts.evol_one_eq_cfc_exp (H : 𝕄) (hH : H.IsHermitian) :
    evol H 1 = cfc (fun z : ℂ ↦ Complex.exp (-I * z)) H := by sorry

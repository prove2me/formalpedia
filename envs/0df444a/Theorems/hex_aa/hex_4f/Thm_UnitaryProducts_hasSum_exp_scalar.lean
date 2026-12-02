-- Prove2me | Theorems.hex_aa.hex_4f.Thm_UnitaryProducts_hasSum_exp_scalar
-- name    : UnitaryProducts.hasSum_exp_scalar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:06:06.648493+00:00
-- url     : https://prove2.me/theorems/aa4fca5e-8f46-5d01-a77f-6ebc6bce7df0
-- title:
--   Unitary Products: has Sum exp scalar
-- statement:
--   The complex exponential as a sum of its power series, in the form the matrix series uses.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Matrix/ExponentialEigenvectors.lean#L35-L38
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Matrix/ExponentialEigenvectors.lean#L35-L38

module
public import Definitions.hex_e1.hex_cc.Def_UnitaryProducts_Corrector_CommutatorRegularity
public import Definitions.hex_f7.hex_a4.Def_UnitaryProducts_Corrector_SeriesIdentity
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_0b.hex_6e.Def_UnitaryProducts_Matrix_ExponentialEigenvectors
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open scoped Matrix
open NormedSpace Complex Set Real
open UnitaryProducts
open UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.hasSum_exp_scalar (z : ℂ) :
    HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ * z ^ n)) (Complex.exp z) := by sorry

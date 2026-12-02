-- Prove2me | Theorems.hex_d2.hex_de.Thm_UnitaryProducts_PaperProof_norm_centeredSymmetrize
-- name    : UnitaryProducts.PaperProof.norm_centeredSymmetrize
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:20:40.79638+00:00
-- url     : https://prove2.me/theorems/d2de8a5c-ab94-5757-bc93-1fc705426f4b
-- title:
--   Paper Proof: norm centered Symmetrize
-- statement:
--   Both half evolutions are unitary, and the scalar phase has modulus one.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredDuhamel.lean#L25-L29
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredDuhamel.lean#L25-L29

module
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.norm_centeredSymmetrize {Θ : 𝕄} (hΘ : Θ.IsHermitian) (V : 𝕄) :
    ‖centeredSymmetrize Θ V‖ = ‖V‖ := by sorry

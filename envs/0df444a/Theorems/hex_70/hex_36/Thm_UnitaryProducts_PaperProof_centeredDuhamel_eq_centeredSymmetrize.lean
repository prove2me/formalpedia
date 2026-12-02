-- Prove2me | Theorems.hex_70.hex_36.Thm_UnitaryProducts_PaperProof_centeredDuhamel_eq_centeredSymmetrize
-- name    : UnitaryProducts.PaperProof.centeredDuhamel_eq_centeredSymmetrize
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:20:46.072294+00:00
-- url     : https://prove2.me/theorems/7036650b-e4ea-5bda-bd51-167f1bb8b885
-- title:
--   Paper Proof: centered Duhamel eq centered Symmetrize
-- statement:
--   The substitution `σ = 1/2 - τ` transports Duhamel's derivative to `X`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredDuhamel.lean#L47-L74
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredDuhamel.lean#L47-L74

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

theorem UnitaryProducts.PaperProof.centeredDuhamel_eq_centeredSymmetrize [NeZero d] (Θ Ωd : 𝕄) :
    centeredDuhamel Θ Ωd = centeredSymmetrize Θ (evolDeriv Θ Ωd) := by sorry

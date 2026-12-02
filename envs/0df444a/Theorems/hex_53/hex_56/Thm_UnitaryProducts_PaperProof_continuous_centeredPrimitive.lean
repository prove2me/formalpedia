-- Prove2me | Theorems.hex_53.hex_56.Thm_UnitaryProducts_PaperProof_continuous_centeredPrimitive
-- name    : UnitaryProducts.PaperProof.continuous_centeredPrimitive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:20:31.125172+00:00
-- url     : https://prove2.me/theorems/5356ffe6-9fb3-59c4-8c47-fe74678e8449
-- title:
--   Paper Proof: continuous centered Primitive
-- statement:
--   The inner integral depends continuously on its upper endpoint.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredDuhamel.lean#L95-L97
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredDuhamel.lean#L95-L97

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

theorem UnitaryProducts.PaperProof.continuous_centeredPrimitive (Ω D : 𝕄) : Continuous (centeredPrimitive Ω D) := by sorry

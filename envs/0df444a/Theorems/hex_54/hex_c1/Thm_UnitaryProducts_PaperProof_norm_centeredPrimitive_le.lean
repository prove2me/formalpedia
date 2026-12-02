-- Prove2me | Theorems.hex_54.hex_c1.Thm_UnitaryProducts_PaperProof_norm_centeredPrimitive_le
-- name    : UnitaryProducts.PaperProof.norm_centeredPrimitive_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:21:04.90021+00:00
-- url     : https://prove2.me/theorems/54c19bce-496a-5a37-ad32-0ced705ecd4d
-- title:
--   Paper Proof: norm centered Primitive le
-- statement:
--   Unitary conjugation gives the sharp length bound for the inner primitive.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredDuhamel.lean#L214-L220
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredDuhamel.lean#L214-L220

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

theorem UnitaryProducts.PaperProof.norm_centeredPrimitive_le {Ω : 𝕄} (hΩ : Ω.IsHermitian) (D : 𝕄) (τ : ℝ) :
    ‖centeredPrimitive Ω D τ‖ ≤ |τ| * ‖D‖ := by sorry

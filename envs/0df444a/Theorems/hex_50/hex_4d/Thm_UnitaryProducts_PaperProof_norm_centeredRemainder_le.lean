-- Prove2me | Theorems.hex_50.hex_4d.Thm_UnitaryProducts_PaperProof_norm_centeredRemainder_le
-- name    : UnitaryProducts.PaperProof.norm_centeredRemainder_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:21:33.226186+00:00
-- url     : https://prove2.me/theorems/504d3acb-a03c-5218-b390-89e682a76774
-- title:
--   Paper Proof: norm centered Remainder le
-- statement:
--   The commutator remainder has norm at most one quarter of the input norm.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredDuhamel.lean#L240-L253
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredDuhamel.lean#L240-L253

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

theorem UnitaryProducts.PaperProof.norm_centeredRemainder_le {Ω : 𝕄} (hΩ : Ω.IsHermitian) (D : 𝕄) :
    ‖centeredRemainder Ω D‖ ≤ ‖D‖ / 4 := by sorry

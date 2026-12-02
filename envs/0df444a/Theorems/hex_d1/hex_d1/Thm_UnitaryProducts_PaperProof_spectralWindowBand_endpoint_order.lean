-- Prove2me | Theorems.hex_d1.hex_d1.Thm_UnitaryProducts_PaperProof_spectralWindowBand_endpoint_order
-- name    : UnitaryProducts.PaperProof.spectralWindowBand_endpoint_order
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:39:53.194005+00:00
-- url     : https://prove2.me/theorems/d1d15d90-3b04-5722-b571-d1d3d985a3ef
-- title:
--   Paper Proof: spectral Window Band endpoint order
-- statement:
--   Definition 2.5(i): a nonempty proper spectral arc with excluded endpoints
--   necessarily has ordered endpoints less than one full turn apart.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/WalkBandGap.lean#L103-L120
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/WalkBandGap.lean#L103-L120

module
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_fc.hex_d3.Def_UnitaryProducts_Paper_FineStepBounds
public import Definitions.hex_29.hex_4d.Def_UnitaryProducts_PaperProof_WalkBandGap
set_option autoImplicit true
@[expose] public section
public section
open Complex Real Set
open UnitaryProducts UnitaryProducts.Paper
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.spectralWindowBand_endpoint_order {U : 𝕄} {a b : ℝ}
    (hband : spectralWindowBand true U a b) : a < b ∧ b < a + 2 * π := by sorry

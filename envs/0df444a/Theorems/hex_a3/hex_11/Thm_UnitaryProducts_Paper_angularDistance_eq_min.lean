-- Prove2me | Theorems.hex_a3.hex_11.Thm_UnitaryProducts_Paper_angularDistance_eq_min
-- name    : UnitaryProducts.Paper.angularDistance_eq_min
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:28:38.621525+00:00
-- url     : https://prove2.me/theorems/a3110c2a-9d07-5fb7-a66b-aec70986412c
-- title:
--   Paper: angular Distance eq min
-- statement:
--   For phases in one turn, the integer minimum is the smaller of the two circular routes.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/CircularBands.lean#L100-L126
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/CircularBands.lean#L100-L126

module
public import Definitions.hex_d4.hex_e6.Def_UnitaryProducts_Spectral_BandTransfer
public import Definitions.hex_15.hex_65.Def_UnitaryProducts_Spectral_SampledWidth
public import Definitions.hex_4f.hex_63.Def_UnitaryProducts_Walks_BandMultiplicity
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "𝔼" => EuclideanSpace ℂ (Fin d)

theorem UnitaryProducts.Paper.angularDistance_eq_min {x y : ℝ} (hxy : x ≤ y) (hyx : y - x ≤ 2 * π) :
    angularDistance x y = min (y-x) (2*π-(y-x)) := by sorry

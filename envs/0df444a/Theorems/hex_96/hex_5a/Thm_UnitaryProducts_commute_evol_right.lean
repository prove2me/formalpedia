-- Prove2me | Theorems.hex_96.hex_5a.Thm_UnitaryProducts_commute_evol_right
-- name    : UnitaryProducts.commute_evol_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:10:48.753591+00:00
-- url     : https://prove2.me/theorems/965a5e9c-6ce8-5716-8a4c-9e08d4fadca8
-- title:
--   Unitary Products: commute evol right
-- statement:
--   What commutes with `G` commutes with `e^{-iuG}`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RoundedTransfer.lean#L44-L45
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RoundedTransfer.lean#L44-L45

module
public import Definitions.hex_39.hex_80.Def_UnitaryProducts_Comparison_UnitStepPathDAT
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_cb.hex_8e.Def_UnitaryProducts_Evolution_RoundedTransfer
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Set Real UnitaryProducts.Corrector MeasureTheory Complex
open UnitaryProducts
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.commute_evol_right {P G : 𝕄} (h : Commute P G) (u : ℝ) : Commute P (evol G u) := by sorry

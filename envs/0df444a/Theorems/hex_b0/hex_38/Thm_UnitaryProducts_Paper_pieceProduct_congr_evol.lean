-- Prove2me | Theorems.hex_b0.hex_38.Thm_UnitaryProducts_Paper_pieceProduct_congr_evol
-- name    : UnitaryProducts.Paper.pieceProduct_congr_evol
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:23:00.285565+00:00
-- url     : https://prove2.me/theorems/b038aa43-ff59-5425-918c-8a3d0bb22d09
-- title:
--   Paper: piece Product congr evol
-- statement:
--   Supports the substitution $t=Ts$ in §3: two ordered products whose factors agree are equal.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/OneVariable.lean#L40-L45
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/OneVariable.lean#L40-L45

module
public import Definitions.hex_aa.hex_24.Def_UnitaryProducts_Paper_EvolutionAndFineSteps
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal Pointwise
open Complex Set MeasureTheory Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]

theorem UnitaryProducts.Paper.pieceProduct_congr_evol {τ τ' : ℕ → ℝ} {G G' : ℕ → 𝕄}
    (h : ∀ j, UnitaryProducts.evol (G j) (τ j) = UnitaryProducts.evol (G' j) (τ' j)) (n : ℕ) :
    UnitaryProducts.pieceProduct τ G n = UnitaryProducts.pieceProduct τ' G' n := by sorry

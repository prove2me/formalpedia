-- Prove2me | Theorems.hex_8f.hex_f6.Thm_UnitaryProducts_norm_evalCLM_apply_le
-- name    : UnitaryProducts.norm_evalCLM_apply_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:02:57.720728+00:00
-- url     : https://prove2.me/theorems/8ff687b0-928b-5fba-a103-e49da5dadb1c
-- title:
--   Unitary Products: norm eval CLM apply le
-- statement:
--   $\|Xv\| \le \|X\|\,\|v\|$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L236-L239
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L236-L239

module
public import Mathlib
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Complex Set MeasureTheory NormedSpace
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.norm_evalCLM_apply_le (v : EuclideanSpace ℂ (Fin d)) (X : 𝕄) :
    ‖evalCLM v X‖ ≤ ‖X‖ * ‖v‖ := by sorry

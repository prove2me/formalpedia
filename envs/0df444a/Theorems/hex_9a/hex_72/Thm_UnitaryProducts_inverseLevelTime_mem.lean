-- Prove2me | Theorems.hex_9a.hex_72.Thm_UnitaryProducts_inverseLevelTime_mem
-- name    : UnitaryProducts.inverseLevelTime_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:07:47.926162+00:00
-- url     : https://prove2.me/theorems/9a7243db-fadf-5ac1-baf1-04d0729ac241
-- title:
--   Unitary Products: inverse Level Time mem
-- statement:
--   Every cut lies in the closed time interval, even when the gauge jumps.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/ExplicitSchedule.lean#L84-L93
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/ExplicitSchedule.lean#L84-L93

module
public import Definitions.hex_ea.hex_6b.Def_UnitaryProducts_Approximation_SimulationError
public import Definitions.hex_6a.hex_9c.Def_UnitaryProducts_Evolution_ExplicitSchedule
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology
open Complex Set MeasureTheory
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.inverseLevelTime_mem {φ : ℝ → ℝ} {T : ℝ} {n : ℕ}
    (hT : 0 ≤ T) (hℓ : 0 ≤ φ T - φ 0) (j : ℕ) :
    inverseLevelTime φ T n j ∈ Icc 0 T := by sorry

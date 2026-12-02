-- Prove2me | Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
-- name    : UnitaryProducts.inverseLevelTime_last
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:07:51.813474+00:00
-- url     : https://prove2.me/theorems/c697575a-6d63-5c51-b570-9fb2d5d1c158
-- title:
--   Unitary Products: inverse Level Time last
-- statement:
--   $t_n = T$ for $n > 0$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/ExplicitSchedule.lean#L80-L81
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/ExplicitSchedule.lean#L80-L81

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

theorem UnitaryProducts.inverseLevelTime_last (φ : ℝ → ℝ) (T : ℝ) {n : ℕ} (hn : 0 < n) :
    inverseLevelTime φ T n n = T := by sorry

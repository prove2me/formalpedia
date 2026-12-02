-- Prove2me | Theorems.hex_93.hex_50.Thm_UnitaryProducts_inverseLevelTime_osc
-- name    : UnitaryProducts.inverseLevelTime_osc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:10:18.4535+00:00
-- url     : https://prove2.me/theorems/93500db5-9a6a-5995-a3b9-4d08aa9c074c
-- title:
--   Unitary Products: inverse Level Time osc
-- statement:
--   the variation bound of Remark 3.9 for the gauge: between consecutive checkpoints it increases
--   by at most
--   $(\varphi(T) - \varphi(0))/n$. No infimum is assumed attained: a point strictly to its right has
--   a superlevel witness to its left. The endpoint levels use monotonicity instead.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/ExplicitSchedule.lean#L149-L157
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/ExplicitSchedule.lean#L149-L157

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

theorem UnitaryProducts.inverseLevelTime_osc {φ : ℝ → ℝ} {T : ℝ} {n j : ℕ}
    (hT : 0 ≤ T) (hφ : MonotoneOn φ (Icc 0 T)) (hj : j < n)
    {x y : ℝ} (hx : inverseLevelTime φ T n j < x) (hxy : x ≤ y)
    (hy : y < inverseLevelTime φ T n (j + 1)) :
    φ y - φ x ≤ (φ T - φ 0) / n := by sorry

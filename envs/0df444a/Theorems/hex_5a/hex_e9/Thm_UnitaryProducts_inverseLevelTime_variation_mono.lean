-- Prove2me | Theorems.hex_5a.hex_e9.Thm_UnitaryProducts_inverseLevelTime_variation_mono
-- name    : UnitaryProducts.inverseLevelTime_variation_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:10:34.62715+00:00
-- url     : https://prove2.me/theorems/5ae98a02-fe26-5c11-badb-5524e2f9dac0
-- title:
--   Unitary Products: inverse Level Time variation mono
-- statement:
--   The inverse-level checkpoints of the variation are nondecreasing (the monotonicity in Remark
--   3.9).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/VariationMain.lean#L45-L49
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/VariationMain.lean#L45-L49

module
public import Definitions.hex_6a.hex_9c.Def_UnitaryProducts_Evolution_ExplicitSchedule
public import Definitions.hex_da.hex_9a.Def_UnitaryProducts_Approximation_VariationGauge
public import Definitions.hex_04.hex_68.Def_UnitaryProducts_Approximation_VariationMain
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology NNReal ENNReal
open Complex Set MeasureTheory
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.inverseLevelTime_variation_mono (H : ℝ → 𝕄) {T : ℝ} (hT : 0 ≤ T) {n : ℕ} :
    Monotone (inverseLevelTime (variationGauge H 0) T n) := by sorry

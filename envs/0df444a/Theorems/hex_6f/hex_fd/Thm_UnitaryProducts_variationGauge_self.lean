-- Prove2me | Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
-- name    : UnitaryProducts.variationGauge_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:08:24.687383+00:00
-- url     : https://prove2.me/theorems/6ffd14e8-e622-5e21-8726-2e1cfd29115e
-- title:
--   Unitary Products: variation Gauge self
-- statement:
--   No variation accumulates on a single point: `V(a) = 0`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/VariationMain.lean#L31-L33
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/VariationMain.lean#L31-L33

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

theorem UnitaryProducts.variationGauge_self (H : ℝ → 𝕄) (a : ℝ) : variationGauge H a a = 0 := by sorry

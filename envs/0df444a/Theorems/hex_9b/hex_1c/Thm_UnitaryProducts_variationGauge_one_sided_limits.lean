-- Prove2me | Theorems.hex_9b.hex_1c.Thm_UnitaryProducts_variationGauge_one_sided_limits
-- name    : UnitaryProducts.variationGauge_one_sided_limits
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:10:42.101467+00:00
-- url     : https://prove2.me/theorems/9b1c3288-ecd8-53bc-84b1-590b856f8908
-- title:
--   Unitary Products: variation Gauge one sided limits
-- statement:
--   Section 3.2: bounded monotone cumulative variation converges from either side.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/VariationRegulated.lean#L63-L76
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/VariationRegulated.lean#L63-L76

module
public import Definitions.hex_04.hex_68.Def_UnitaryProducts_Approximation_VariationMain
public import Definitions.hex_3f.hex_1f.Def_UnitaryProducts_Approximation_VariationRegulated
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open Set Filter
open scoped Topology Matrix.Norms.L2Operator
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.variationGauge_one_sided_limits {H : ℝ → 𝕄} {a b : ℝ}
    (hH : BoundedVariationOn H (Icc a b)) :
    (∀ t ∈ Ico a b, Tendsto (variationGauge H a) (𝓝[>] t)
      (𝓝 (sInf (variationGauge H a '' Ioo t b)))) ∧
    (∀ t ∈ Ioc a b, Tendsto (variationGauge H a) (𝓝[<] t)
      (𝓝 (sSup (variationGauge H a '' Ioo a t)))) := by sorry

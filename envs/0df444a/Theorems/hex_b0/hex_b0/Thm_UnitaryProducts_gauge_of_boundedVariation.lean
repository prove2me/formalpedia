-- Prove2me | Theorems.hex_b0.hex_b0.Thm_UnitaryProducts_gauge_of_boundedVariation
-- name    : UnitaryProducts.gauge_of_boundedVariation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:07:21.202898+00:00
-- url     : https://prove2.me/theorems/b0b065cc-47ec-5a76-b572-9ad5e8189a91
-- title:
--   Unitary Products: gauge of bounded Variation
-- statement:
--   Finite total variation produces a gauge without any continuity hypothesis:
--   $\|H(t)-H(s)\|\le\ell(t)-\ell(s)$ for $s\le t$, the first step of the proof of the variation bound
--   of Remark 3.9.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/VariationGauge.lean#L51-L56
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/VariationGauge.lean#L51-L56

module
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Definitions.hex_3b.hex_08.Def_UnitaryProducts_Approximation_LevelPartitions
public import Definitions.hex_da.hex_9a.Def_UnitaryProducts_Approximation_VariationGauge
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open Set
open scoped Matrix.Norms.L2Operator NNReal ENNReal
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.gauge_of_boundedVariation {H : ℝ → 𝕄} {a b : ℝ}
    (hH : BoundedVariationOn H (Icc a b)) : Gauge H (variationGauge H a) a b := by sorry

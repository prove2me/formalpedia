-- Prove2me | Theorems.hex_82.hex_0d.Thm_UnitaryProducts_variationGauge_sub
-- name    : UnitaryProducts.variationGauge_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:10:22.182173+00:00
-- url     : https://prove2.me/theorems/820d741a-9077-5cce-a15a-77434da0b2e9
-- title:
--   Unitary Products: variation Gauge sub
-- statement:
--   Each increment of cumulative variation is exactly the variation on that subinterval.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/VariationGauge.lean#L37-L46
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/VariationGauge.lean#L37-L46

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

theorem UnitaryProducts.variationGauge_sub {H : ℝ → 𝕄} {a b s t : ℝ}
    (hH : BoundedVariationOn H (Icc a b)) (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (hst : s ≤ t) :
    variationGauge H a t - variationGauge H a s = (eVariationOn H (Icc s t)).toReal := by sorry

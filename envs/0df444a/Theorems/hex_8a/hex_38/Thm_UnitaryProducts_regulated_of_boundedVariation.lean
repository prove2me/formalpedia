-- Prove2me | Theorems.hex_8a.hex_38.Thm_UnitaryProducts_regulated_of_boundedVariation
-- name    : UnitaryProducts.regulated_of_boundedVariation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:14:14.461377+00:00
-- url     : https://prove2.me/theorems/8a381c20-16f0-536c-84f5-28381c7139c0
-- title:
--   Unitary Products: regulated of bounded Variation
-- statement:
--   Finite total variation gives both one-sided limits, including at the endpoints: the claim of
--   §3.2 that a path of finite variation is regulated (Definition 2.1).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/VariationRegulated.lean#L80-L93
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/VariationRegulated.lean#L80-L93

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

theorem UnitaryProducts.regulated_of_boundedVariation {H : ℝ → 𝕄} {a b : ℝ}
    (hH : BoundedVariationOn H (Icc a b)) : Regulated H a b := by sorry

-- Prove2me | Theorems.hex_d0.hex_97.Thm_UnitaryProducts_regulatedEvolution_hasDerivWithinAt
-- name    : UnitaryProducts.regulatedEvolution_hasDerivWithinAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:15:26.654117+00:00
-- url     : https://prove2.me/theorems/d09760c5-8358-57d2-8775-88cdbd8a83e1
-- title:
--   Unitary Products: regulated Evolution has Deriv Within At
-- statement:
--   `regulatedEvolution` solves $iU' = HU$ at every point where $H$ is continuous relative to
--   $[0,T]$, one-sided at the endpoints.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RegulatedExistence.lean#L456-L463
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RegulatedExistence.lean#L456-L463

module
public import Definitions.hex_ea.hex_ea.Def_UnitaryProducts_Evolution_PartitionIndependent
public import Definitions.hex_bb.hex_75.Def_UnitaryProducts_Evolution_RegulatedExistence
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Filter MeasureTheory
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.regulatedEvolution_hasDerivWithinAt {H : ℝ → 𝕄} {T : ℝ}
    (hT : 0 ≤ T) (hreg : Regulated H 0 T)
    (hH : ∀ t ∈ Icc 0 T, (H t).IsHermitian) {t : ℝ}
    (ht : t ∈ Icc 0 T) (hc : ContinuousWithinAt H (Icc 0 T) t) :
    HasDerivWithinAt (regulatedEvolution hT hreg hH)
      (-I • (H t * regulatedEvolution hT hreg hH t)) (Icc 0 T) t := by sorry

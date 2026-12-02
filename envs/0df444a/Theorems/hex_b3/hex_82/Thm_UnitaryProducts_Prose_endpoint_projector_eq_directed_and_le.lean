-- Prove2me | Theorems.hex_b3.hex_82.Thm_UnitaryProducts_Prose_endpoint_projector_eq_directed_and_le
-- name    : UnitaryProducts.Prose.endpoint_projector_eq_directed_and_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:41:08.520066+00:00
-- url     : https://prove2.me/theorems/b3823105-3a44-5870-a6c0-7df30ec6d038
-- title:
--   Prose: endpoint projector eq directed and le
-- statement:
--   Section 3, proof of the unnumbered endpoint projector estimate: at either endpoint, the full
--   projector error equals
--   the directed error and is at most `ε / (Γ - ε)`. The index projectors are the paper's hull
--   and enlarged-hull projectors by `Paper.hull_windowProj_eq_bandProj`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/FineSteps.lean#L307-L330
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/FineSteps.lean#L307-L330

module
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_26.hex_5d.Def_UnitaryProducts_Approximation_JRSComparison
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Set MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.endpoint_projector_eq_directed_and_le {A D : 𝕄}
    (hA : A.IsHermitian) (hD : D.IsHermitian) {S : Finset (Fin d)}
    (hS : Paper.IsBand hA S) (he : ‖A - D‖ < Paper.bandGap hA hS / 2) :
    ‖Paper.bandProj S A - Paper.bandProj S D‖ =
      ‖(1 - Paper.bandProj S D) * Paper.bandProj S A‖ ∧
    ‖(1 - Paper.bandProj S D) * Paper.bandProj S A‖ ≤
      ‖A - D‖ / (Paper.bandGap hA hS - ‖A - D‖) := by sorry

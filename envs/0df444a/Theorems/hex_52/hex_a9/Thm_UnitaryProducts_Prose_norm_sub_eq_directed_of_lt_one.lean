-- Prove2me | Theorems.hex_52.hex_a9.Thm_UnitaryProducts_Prose_norm_sub_eq_directed_of_lt_one
-- name    : UnitaryProducts.Prose.norm_sub_eq_directed_of_lt_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:41:00.071699+00:00
-- url     : https://prove2.me/theorems/52a92517-9b15-56f6-b451-37c1f391d132
-- title:
--   Prose: norm sub eq directed of lt one
-- statement:
--   Section 3, proof of the unnumbered endpoint projector estimate: the directed projector distance
--   equals the full
--   projector distance whenever that distance is below one.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/FineSteps.lean#L154-L161
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/FineSteps.lean#L154-L161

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

theorem UnitaryProducts.Prose.norm_sub_eq_directed_of_lt_one {P Q : 𝕄}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hclose : ‖P - Q‖ < 1) :
    ‖P - Q‖ = ‖(1 - Q) * P‖ := by sorry

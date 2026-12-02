-- Prove2me | Theorems.hex_5e.hex_1e.Thm_UnitaryProducts_Prose_quadrature_accumulated_orders
-- name    : UnitaryProducts.Prose.quadrature_accumulated_orders
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:31:13.970223+00:00
-- url     : https://prove2.me/theorems/5e1ee0d3-43ab-5520-a308-b2c492200344
-- title:
--   Prose: quadrature accumulated orders
-- statement:
--   Summing `T` local first-order errors gives an `O(1)` total, whereas
--   summing `T` local second-order errors gives an `O(1/T)` total.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnifiedQuadrature.lean#L304-L321
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnifiedQuadrature.lean#L304-L321

module
public import Definitions.hex_6f.hex_41.Def_UnitaryProducts_Prose_SharpnessExpansion
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory NormedSpace
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.quadrature_accumulated_orders {T : ℕ} (hT : 0 < T)
    (E F : ℕ → 𝕄) {L C : ℝ}
    (hE : ∀ j < T, ‖E j‖ ≤ L / T)
    (hF : ∀ j < T, ‖F j‖ ≤ C / (T : ℝ) ^ 2) :
    ‖∑ j ∈ Finset.range T, E j‖ ≤ L ∧
    ‖∑ j ∈ Finset.range T, F j‖ ≤ C / T := by sorry

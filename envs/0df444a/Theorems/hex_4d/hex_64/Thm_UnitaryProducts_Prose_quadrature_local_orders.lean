-- Prove2me | Theorems.hex_4d.hex_64.Thm_UnitaryProducts_Prose_quadrature_local_orders
-- name    : UnitaryProducts.Prose.quadrature_local_orders
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:50:00.357903+00:00
-- url     : https://prove2.me/theorems/4d6483bb-e5a7-59d1-83b5-e2cdf75b54a4
-- title:
--   Prose: quadrature local orders
-- statement:
--   On each unit-time step, a Lipschitz Hamiltonian gives first-order left
--   quadrature error, and its Lipschitz derivative gives second-order trapezoidal
--   error. This supplies the local orders in the paragraph before Example 4.3.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnifiedQuadrature.lean#L226-L286
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnifiedQuadrature.lean#L226-L286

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

theorem UnitaryProducts.Prose.quadrature_local_orders {H Hd : ℝ → 𝕄} {T j : ℕ} (hT : 0 < T) (hj : j < T)
    {L h : ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    (hL : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖H t - H s‖ ≤ L * |t - s|)
    (hl : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖Hd t - Hd s‖ ≤ h * |t - s|) :
    ‖H (j / T) - ∫ u in (0 : ℝ)..1, H ((j + u) / T)‖ ≤ L / T ∧
    ‖(1 / 2 : ℝ) • (H (j / T) + H ((j + 1 : ℝ) / T)) -
      ∫ u in (0 : ℝ)..1, H ((j + u) / T)‖ ≤ 3 * h / (4 * (T : ℝ) ^ 2) := by sorry

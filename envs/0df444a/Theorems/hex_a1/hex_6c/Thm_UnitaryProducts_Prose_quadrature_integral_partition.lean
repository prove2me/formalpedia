-- Prove2me | Theorems.hex_a1.hex_6c.Thm_UnitaryProducts_Prose_quadrature_integral_partition
-- name    : UnitaryProducts.Prose.quadrature_integral_partition
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:50:02.052162+00:00
-- url     : https://prove2.me/theorems/a16c1e95-371c-52e3-8565-1864ee21a0bd
-- title:
--   Prose: quadrature integral partition
-- statement:
--   The cell integrals in the quadrature interpretation partition the full
--   integral, including its rescaled Hamiltonian specialization.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnifiedQuadrature.lean#L290-L300
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnifiedQuadrature.lean#L290-L300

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

theorem UnitaryProducts.Prose.quadrature_integral_partition {K : ℝ → 𝕄} (T : ℕ)
    (hi : IntervalIntegrable K volume 0 T) :
    (∑ j ∈ Finset.range T, ∫ u in (0 : ℝ)..1, K ((j : ℝ) + u)) =
      ∫ t in (0 : ℝ)..T, K t := by sorry

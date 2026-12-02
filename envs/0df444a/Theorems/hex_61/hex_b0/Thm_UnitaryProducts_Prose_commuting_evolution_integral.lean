-- Prove2me | Theorems.hex_61.hex_b0.Thm_UnitaryProducts_Prose_commuting_evolution_integral
-- name    : UnitaryProducts.Prose.commuting_evolution_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:49:53.45388+00:00
-- url     : https://prove2.me/theorems/61b01ece-3e74-5a9a-8d34-e2ede5af2072
-- title:
--   Prose: commuting evolution integral
-- statement:
--   For pairwise commuting regulated Hermitian generators, evolution is the
--   exponential of the integrated generator. The primitive solves the evolution
--   ODE off the countable discontinuity set, and uniqueness identifies it.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnifiedQuadrature.lean#L117-L167
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnifiedQuadrature.lean#L117-L167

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

theorem UnitaryProducts.Prose.commuting_evolution_integral [NeZero d] {K U : ℝ → 𝕄} {T : ℝ}
    (hT : 0 ≤ T) (hreg : Regulated K 0 T)
    (hh : ∀ t ∈ Icc (0 : ℝ) T, (K t).IsHermitian)
    (hc : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, Commute (K s) (K t))
    (hU : IsEvolution K U 0 T) :
    U T = NormedSpace.exp (-I • ∫ t in (0 : ℝ)..T, K t) := by sorry

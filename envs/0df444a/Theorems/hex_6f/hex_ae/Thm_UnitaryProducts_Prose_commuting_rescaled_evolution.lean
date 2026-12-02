-- Prove2me | Theorems.hex_6f.hex_ae.Thm_UnitaryProducts_Prose_commuting_rescaled_evolution
-- name    : UnitaryProducts.Prose.commuting_rescaled_evolution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:30:37.434232+00:00
-- url     : https://prove2.me/theorems/6faeaa3d-a30e-5a94-bbc1-52fd7f159ed8
-- title:
--   Prose: commuting rescaled evolution
-- statement:
--   Section 4's commuting quadrature identity, in the paper's rescaled clock.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnifiedQuadrature.lean#L170-L179
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnifiedQuadrature.lean#L170-L179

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

theorem UnitaryProducts.Prose.commuting_rescaled_evolution [NeZero d] {H U : ℝ → 𝕄} {T : ℝ}
    (hT : 0 < T) (hreg : IsRegulated H 0 1)
    (hh : ∀ t ∈ Icc (0 : ℝ) 1, (H t).IsHermitian)
    (hc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, Commute (H s) (H t))
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T) :
    U T = NormedSpace.exp (-I • ∫ t in (0 : ℝ)..T, H (t / T)) := by sorry

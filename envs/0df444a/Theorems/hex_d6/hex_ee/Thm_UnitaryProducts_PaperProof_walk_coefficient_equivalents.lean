-- Prove2me | Theorems.hex_d6.hex_ee.Thm_UnitaryProducts_PaperProof_walk_coefficient_equivalents
-- name    : UnitaryProducts.PaperProof.walk_coefficient_equivalents
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:25:15.039209+00:00
-- url     : https://prove2.me/theorems/d6ee413e-0800-5896-b749-2f4f7fb0ced3
-- title:
--   Paper Proof: walk coefficient equivalents
-- statement:
--   The asymptotic equivalents displayed in Appendix B.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/WalkCoefficients.lean#L134-L152
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/WalkCoefficients.lean#L134-L152

module
public import Definitions.hex_61.hex_23.Def_UnitaryProducts_PaperProof_ScalarGapLimits
public import Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
public import Definitions.hex_6a.hex_01.Def_UnitaryProducts_PaperProof_WalkCoefficients
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter
open scoped Topology
open UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof

theorem UnitaryProducts.PaperProof.walk_coefficient_equivalents :
    Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun θ ↦ uniform_c0 (2 * π - θ) * walkLogSlope (2 * π - θ))
      (fun θ ↦ 1 / θ ^ 2) ∧
    Asymptotics.IsEquivalent (𝓝[>] 0) (fun θ ↦ walkUniformSecond (2 * π - θ))
      (fun θ ↦ 1 / θ ^ 2) ∧
    Asymptotics.IsEquivalent (𝓝[>] 0) (fun θ ↦ walk_square (2 * π - θ))
      (fun θ ↦ (8 / π + 5 * π / 2 + 2) / θ ^ 3) := by sorry

-- Prove2me | Theorems.hex_59.hex_cc.Thm_UnitaryProducts_PaperProof_walk_collect
-- name    : UnitaryProducts.PaperProof.walk_collect
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:46:14.303641+00:00
-- url     : https://prove2.me/theorems/59cc728f-e4fe-58cd-9982-6b32325ad705
-- title:
--   Paper Proof: walk collect
-- statement:
--   Substitution of the logarithm derivative bounds collects precisely `c₂`.
--   This is the last algebraic step of the proof of Theorem 4.6.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/WalkCoefficients.lean#L26-L35
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/WalkCoefficients.lean#L26-L35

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

theorem UnitaryProducts.PaperProof.walk_collect (w E L M : ℝ) :
    uniform_c0 w * (walkLogSlope w * E) +
      (1 / 24 + frameBound w) *
        (walkLogSlope w * M + L ^ 2 / Real.cos (w / 4) ^ 2) +
      (uniform_c1 w + frameBound w - frameBound 0) * (walkLogSlope w * L) ^ 2 +
      2 * frameLip w * L * (walkLogSlope w * L) =
    uniform_c0 w * walkLogSlope w * E + walkUniformSecond w * M +
      walk_square w * L ^ 2 := by sorry

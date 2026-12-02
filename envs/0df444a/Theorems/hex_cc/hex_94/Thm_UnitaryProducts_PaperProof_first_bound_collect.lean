-- Prove2me | Theorems.hex_cc.hex_94.Thm_UnitaryProducts_PaperProof_first_bound_collect
-- name    : UnitaryProducts.PaperProof.first_bound_collect
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:38:46.801783+00:00
-- url     : https://prove2.me/theorems/cc94765e-30a1-52e2-99cc-5d8f4fbe49d5
-- title:
--   Paper Proof: first bound collect
-- statement:
--   Substituting `‖H′‖ ≤ κ ‖W′‖` into the first endpoint bound replaces exactly
--   the two endpoint contributions of `c₂` by `2 N′ κ²`; all other terms agree.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ProductCoefficients.lean#L24-L35
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ProductCoefficients.lean#L24-L35

module
public import Definitions.hex_6a.hex_01.Def_UnitaryProducts_PaperProof_WalkCoefficients
public import Definitions.hex_b9.hex_35.Def_UnitaryProducts_PaperProof_ProductCoefficients
set_option autoImplicit true
@[expose] public section
public section
open Real Filter
open scoped Topology
open UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof

theorem UnitaryProducts.PaperProof.first_bound_collect (w E L M : ℝ) :
    uniform_c0 w * (walkLogSlope w * E) +
      (1 / 24 + frameBound w) *
        (walkLogSlope w * M + L ^ 2 / Real.cos (w / 4) ^ 2) +
      (uniform_c1 w + 2 * frameLip w) * (walkLogSlope w * L) ^ 2 =
    uniform_c0 w * walkLogSlope w * E + walkUniformSecond w * M +
      (walk_square w -
        (2 * frameLip w * walkLogSlope w +
          (frameBound w - frameBound 0) * walkLogSlope w ^ 2) +
        2 * frameLip w * walkLogSlope w ^ 2) * L ^ 2 := by sorry

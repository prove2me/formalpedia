-- Prove2me | Theorems.hex_80.hex_63.Thm_FD1D_TreeSymmetry_leafSwap_exchanges_rightBlock_general
-- name    : FD1D.TreeSymmetry.leafSwap_exchanges_rightBlock_general
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:12:19.432535+00:00
-- url     : https://prove2.me/theorems/8063f2d1-9d05-5eef-843e-32855307911b
-- title:
--   Tree Symmetry: leaf Swap exchanges right Block general
-- statement:
--   The Tree Symmetry construction uses the leaf Swap exchanges right Block general property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L511-L517
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L511-L517

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry

theorem FD1D.TreeSymmetry.leafSwap_exchanges_rightBlock_general
    {d L : ℕ} (hdL : d < L) (v : DyadicNode d) (w : DyadicNode L) :
    leafSwap hdL v w ∈
        leafBlock (show d + 1 ≤ L by omega) (leftChild v) ↔
      w ∈ leafBlock (show d + 1 ≤ L by omega) (rightChild v) := by sorry

-- Prove2me | Theorems.hex_66.hex_b7.Thm_FD1D_TreeSymmetry_leafSwapWithGap_exchanges_rightBlock
-- name    : FD1D.TreeSymmetry.leafSwapWithGap_exchanges_rightBlock
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:53:30.016022+00:00
-- url     : https://prove2.me/theorems/66b7574d-cb3f-5273-b220-1deb15efbbc4
-- title:
--   Tree Symmetry: leaf Swap With Gap exchanges right Block
-- statement:
--   The Tree Symmetry construction uses the leaf Swap With Gap exchanges right Block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L482-L489
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L482-L489

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry

theorem FD1D.TreeSymmetry.leafSwapWithGap_exchanges_rightBlock
    {d L : ℕ} (v : DyadicNode d) (r : ℕ)
    (hlevel : (d + 1) + r = L) (w : DyadicNode L) :
    leafSwapWithGap v r hlevel w ∈
        leafBlock (show d + 1 ≤ L by omega) (leftChild v) ↔
      w ∈ leafBlock (show d + 1 ≤ L by omega) (rightChild v) := by sorry

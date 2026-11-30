-- Prove2me | Theorems.hex_4f.hex_44.Thm_FD1D_TreeSymmetry_leafSwap_exchanges_leftBlock
-- name    : FD1D.TreeSymmetry.leafSwap_exchanges_leftBlock
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:53:02.669082+00:00
-- url     : https://prove2.me/theorems/4f448049-1669-53a4-b01d-f6c97dd3bb7d
-- title:
--   Tree Symmetry: leaf Swap exchanges left Block
-- statement:
--   The Tree Symmetry construction uses the leaf Swap exchanges left Block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L443-L451
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L443-L451

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry

theorem FD1D.TreeSymmetry.leafSwap_exchanges_leftBlock
    {d n : ℕ} (v : DyadicNode d)
    (w : DyadicNode ((d + 1) + n)) :
    subtreeSwap v n w ∈
        leafBlock (show d + 1 ≤ (d + 1) + n by omega) (rightChild v) ↔
      w ∈ leafBlock (show d + 1 ≤ (d + 1) + n by omega) (leftChild v) := by sorry

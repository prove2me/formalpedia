-- Prove2me | Theorems.hex_93.hex_da.Thm_FD1D_TreeSymmetry_leafSwap_exchanges_rightBlock
-- name    : FD1D.TreeSymmetry.leafSwap_exchanges_rightBlock
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:53:34.48515+00:00
-- url     : https://prove2.me/theorems/93da26a7-4118-4928-9e6a-bf3cd3501df8
-- title:
--   Tree Symmetry: leaf Swap exchanges right Block
-- statement:
--   The Tree Symmetry construction uses the leaf Swap exchanges right Block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L453-L461
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L453-L461

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry

theorem FD1D.TreeSymmetry.leafSwap_exchanges_rightBlock
    {d n : ℕ} (v : DyadicNode d)
    (w : DyadicNode ((d + 1) + n)) :
    subtreeSwap v n w ∈
        leafBlock (show d + 1 ≤ (d + 1) + n by omega) (leftChild v) ↔
      w ∈ leafBlock (show d + 1 ≤ (d + 1) + n by omega) (rightChild v) := by sorry

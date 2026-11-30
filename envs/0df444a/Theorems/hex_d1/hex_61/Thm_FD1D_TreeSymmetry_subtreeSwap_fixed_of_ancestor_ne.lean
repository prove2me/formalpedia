-- Prove2me | Theorems.hex_d1.hex_61.Thm_FD1D_TreeSymmetry_subtreeSwap_fixed_of_ancestor_ne
-- name    : FD1D.TreeSymmetry.subtreeSwap_fixed_of_ancestor_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:05:43.242598+00:00
-- url     : https://prove2.me/theorems/d161e8cd-56ea-5f01-94f0-0500ded1ce9e
-- title:
--   Tree Symmetry: subtree Swap fixed of ancestor ne
-- statement:
--   A node outside the two exchanged descendant blocks is fixed pointwise.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L121-L146
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L121-L146

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry

theorem FD1D.TreeSymmetry.subtreeSwap_fixed_of_ancestor_ne
    {d r : ℕ} (v : DyadicNode d)
    (w : DyadicNode ((d + 1) + r))
    (hleft : ancestorNode r w ≠ leftChild v)
    (hright : ancestorNode r w ≠ rightChild v) :
    subtreeSwap v r w = w := by sorry

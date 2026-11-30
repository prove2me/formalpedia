-- Prove2me | Theorems.hex_57.hex_9b.Thm_FD1D_TreeSymmetry_leafSwap_preserves_otherBlock_general
-- name    : FD1D.TreeSymmetry.leafSwap_preserves_otherBlock_general
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:12:32.506536+00:00
-- url     : https://prove2.me/theorems/579b2007-5ab5-5307-bb8d-ab04f611f2f8
-- title:
--   Tree Symmetry: leaf Swap preserves other Block general
-- statement:
--   The Tree Symmetry construction uses the leaf Swap preserves other Block general property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L519-L527
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L519-L527

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry

theorem FD1D.TreeSymmetry.leafSwap_preserves_otherBlock_general
    {d L : ℕ} (hdL : d < L) (v : DyadicNode d)
    (u : DyadicNode (d + 1))
    (hleft : u ≠ leftChild v) (hright : u ≠ rightChild v)
    (w : DyadicNode L) :
    leafSwap hdL v w ∈ leafBlock (show d + 1 ≤ L by omega) u ↔
      w ∈ leafBlock (show d + 1 ≤ L by omega) u := by sorry
